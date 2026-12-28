import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from ap import contracts, daily, dashboard, gate, proof, setup, team
from ap.core import Project
from ap.frontends import adapters

SHIPPING="(arg0 < 5000 and result == 499) or (arg0 >= 5000 and result == 0)"
TYPESCRIPT="export function shipping(cents: number): number { return cents < 5000 ? 499 : 0; }"
CLAMP="export function clamp(x,lo,hi){return Math.min(hi, Math.max(lo, x));}"


class Product(unittest.TestCase):
    def setUp(self):
        t=tempfile.TemporaryDirectory()
        self.addCleanup(t.cleanup)
        self.root=Path(t.name).resolve()
        self.db=Project(self.root,adapters())
        self.src=self.root/"counter.py"
        self.src.write_text("def increment(x): return x + 1\n")
        self.manifest=self.db.store/"team.json"
        stack=contextlib.ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(patch.dict(os.environ,ANYPROOF_HOME=str(self.root/".cache")))
        stack.enter_context(contextlib.redirect_stdout(io.StringIO()))

    def protect(self):
        team.protect(self.db,"counter.py","increment","increment")

    def test_no_execution_during_setup(self):
        self.src.write_text("raise RuntimeError('must not execute')")
        self.protect()
        self.assertEqual(team.verify(self.db,False),0)
        self.assertEqual(daily.verdict(daily.review(self.db,[])),2)
        self.assertEqual(team.verify(self.db,True),2)

    def test_stale_rule_and_lookup(self):
        self.protect()
        self.assertEqual(team.verify(self.db,True),0)
        self.assertEqual(daily.verdict(daily.review(self.db,[])),0)
        obj=gate.read(self.manifest)
        obj["checks"][0]["rule"]["cases"][0]["expect"]=99
        self.manifest.write_text(json.dumps(obj))
        self.assertEqual(contracts.lookup(self.db,"increment")["matches"][0]["state"],"stale")
        self.assertEqual(team.verify(self.db,True),3)
        self.assertEqual(daily.verdict(daily.review(self.db,[])),3)

    def test_base_branch_controls(self):
        self.protect()
        team.setup_ci(self.db)
        team.setup_ci(self.db)
        check=self.root/".github/anyproof/check.py"
        other=self.root/"candidate"
        other.mkdir()
        def run():
            return subprocess.run([sys.executable,"-I",str(check),str(self.manifest),str(other)],
                                  capture_output=True,timeout=20).returncode
        self.assertEqual(run(),2)
        (other/"counter.py").write_text(self.src.read_text())
        self.assertEqual(run(),0)
        (other/"counter.py").write_text("def increment(x): return x - 1\n")
        self.assertEqual(run(),3)
        check.write_text("custom")
        with self.assertRaises(ValueError):
            team.setup_ci(self.db)
        self.assertEqual(check.read_text(),"custom")

    def test_bad_rule(self):
        r=team.rules(self.db)["increment"]
        for update in (dict(argv=["bash"]),dict(id="../test"),dict(cases=[]),dict(cases=[{}])):
            with self.assertRaises(ValueError):
                gate.rule(dict(r,**update))

    def test_install_custom(self):
        path=self.root/"rule.json"
        r=dict(team.rules(self.db)["increment"],id="my-increment")
        path.write_text(json.dumps(r))
        team.pack(self.db,"validate",str(path))
        team.pack(self.db,"install",str(path))
        self.assertEqual(team.rules(self.db)["my-increment"],r)
        with self.assertRaises(ValueError):
            team.pack(self.db,"install",str(path))

    def test_recipe_exchange(self):
        f=self.root/"example.json"
        f.write_text(json.dumps(dict(version=1,source="counter.py",symbol="increment",
            claim="Check input",kind="test",argv=["python-plugin","{source}"],pass_marker="pass")))
        team.integration(self.db,"validate",str(f))
        team.integration(self.db,"install",str(f))
        self.assertTrue((self.db.store/"recipes/example.json").is_file())
        with self.assertRaises(FileExistsError):
            team.integration(self.db,"install",str(f))

    def test_dashboard_escaping(self):
        self.protect()
        obj=gate.read(self.manifest)
        obj["checks"][0]["rule"]["description"]="</script><script>alert(1)</script>"
        self.manifest.write_text(json.dumps(obj))
        dashboard.render(self.db,None,True)
        html=(self.db.store/"dashboard.html").read_text()
        self.assertNotIn("<script>alert(1)",html)
        self.assertIn("Pending team check",html)
        with self.assertRaises(FileExistsError):
            dashboard.render(self.db,str(self.src),True)

    def test_symlinks(self):
        (self.root/"linked.py").symlink_to(self.src)
        with self.assertRaises(ValueError):
            team.protect(self.db,"linked.py","increment","increment")
        with self.assertRaises(ValueError):
            gate.safe(self.root,"../outside")

    def test_config_repeat_preserves_others(self):
        home=self.root/"config"
        home.mkdir()
        f=home/"hooks.json"
        f.write_text(json.dumps({"hooks":{"Stop":[{"hooks":[{"type":"command","command":"true"}]}]}}))
        # Encode the same interpreter path the installer would use.
        import shlex
        cmd=shlex.join([str(ROOT/".venv/bin/python"),"-I",str(ROOT/"codex_hook.py")])
        cfg={"hooks":{k:[{"hooks":[{"type":"command","command":cmd}]}] for k in ("Stop","SessionStart")}}
        with patch.object(setup,"call",return_value=json.dumps(cfg)):
            self.assertEqual(len(setup.configure_codex(ROOT,home)),2)
            self.assertEqual(setup.configure_codex(ROOT,home),[])
        self.assertEqual(len(gate.read(f)["hooks"]["Stop"]),2)

    def test_proof_boundary(self):
        self.assertEqual(proof.analyze(TYPESCRIPT,".ts","shipping",SHIPPING)[0],"proved")
        state,note=proof.analyze(TYPESCRIPT.replace("< ","<= "),".ts","shipping",SHIPPING)
        self.assertEqual(state,"refuted")
        self.assertIn("5000",note)

    def test_clamp(self):
        self.assertEqual(proof.analyze(CLAMP,".mjs","clamp",
            "arg1 > arg2 or (result >= arg1 and result <= arg2)")[0],"proved")

    def test_reject_effects_and_asi(self):
        for body in ("return\nx", "return x + 1", "return Math.random()", "log(x);return x",
                     "return 9007199254740992"):
            with self.assertRaises(ValueError):
                proof.analyze("export function f(x){"+body+"}",".js","f","result == arg0")

    def test_module_changes_stale(self):
        f=self.root/"checkout.ts"
        f.write_text(TYPESCRIPT)
        proof.prove(self.db,"checkout.ts","shipping",SHIPPING)
        f.write_text("console.log(1);\n"+TYPESCRIPT)
        self.assertEqual(daily.review(self.db,[])[0]["state"],"stale")

    def test_native_languages(self):
        for name,symbol,rule,text in [("names.rb","unique","unique","def unique(items)\nitems.uniq\nend"),
                ("limits.mjs","clamp","clamp",CLAMP),("checkout.ts","shipping","shipping",TYPESCRIPT)]:
            if not shutil.which(gate.LANG[Path(name).suffix]):
                self.skipTest("missing native runtime")
            (self.root/name).write_text(text)
            team.protect(self.db,name,symbol,rule)
        self.assertEqual(team.verify(self.db,True),0)
