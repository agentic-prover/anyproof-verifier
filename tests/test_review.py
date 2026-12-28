import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[1]


class ReviewTests(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root=Path(tmp.name).resolve()
        self.git("init","-q","-b","main")

    def git(self,*args):
        subprocess.run(["git","-c","user.name=QA","-c","user.email=qa@example.invalid",*args],
                       cwd=self.root,check=True)

    def review(self,*args):
        proc=subprocess.run([sys.executable,"-I",str(ROOT/"anyproof.py"),"review","--json",*args],
                            cwd=self.root,capture_output=True,text=True)
        self.assertIn(proc.returncode,[0,2,3],proc.stderr)
        obj=json.loads(proc.stdout)
        self.assertEqual(obj["exit_code"],proc.returncode)
        return obj["items"]

    def test_unborn_and_staged(self):
        src=self.root/"new file.py"
        src.write_text("raise RuntimeError('must not run')\n")
        self.assertEqual(self.review()[0]["state"],"unspecified")
        self.git("add",".")
        self.assertEqual(self.review()[0]["path"],src.name)
        self.assertFalse((self.root/".anyproof").exists())

    def test_branch_and_removal(self):
        src=self.root/"price.py"
        src.write_text("def price(x): return x\n")
        self.git("add",".")
        self.git("commit","-qm","base")
        self.assertFalse(self.review())
        self.git("switch","-qc","feature")
        src.unlink()
        self.git("commit","-qam","remove")
        self.assertEqual(self.review("--base","main")[0]["state"],"removed")

    def test_corrupt_team(self):
        (self.root/".anyproof").mkdir()
        (self.root/".anyproof/team.json").write_text("{")
        self.assertEqual(self.review()[0]["state"],"error")

    def test_compact_gaps(self):
        source = "".join(f"def util{i}(a): return a\n" for i in range(20))
        source += ("def clamp(x, lower, upper):\n    if lower >= upper: raise ValueError()\n"
                   "    return min(max(x, lower), upper)\n")
        (self.root/"maths.py").write_text(source)
        raw = self.review()
        self.assertEqual(len(raw), 21)
        proc = subprocess.run([sys.executable,"-I",str(ROOT/"anyproof.py"),"review"],
                              cwd=self.root,capture_output=True,text=True)
        self.assertEqual(proc.returncode, 3)
        self.assertIn("expected", proc.stdout)
        self.assertIn("17 more", proc.stdout)
        self.assertEqual(proc.stdout.count("State the expected behavior"), 1)
        self.assertFalse((self.root/".anyproof").exists())

    def test_focus_on_changed_functions_and_callers(self):
        src = self.root/"helpers.py"
        src.write_text("def unrelated(x): return x\ndef step(x): return x + 1\n"
                       "def caller(x): return step(x)\n")
        self.git("add",".")
        self.git("commit","-qm","base")
        self.git("switch","-qc","feature")
        src.write_text(src.read_text().replace("x + 1", "x + 2"))
        self.assertEqual({r["symbol"] for r in self.review()}, {"caller", "step"})
        self.git("commit","-qam","change step")
        self.assertEqual({r["symbol"] for r in self.review("--base","main")}, {"caller", "step"})
        src.write_text("scale = 2\n" + src.read_text())
        self.assertIn("unrelated", {r["symbol"] for r in self.review("--base","main")})

    def test_keep_unchanged_findings(self):
        src = self.root/"helpers.py"
        src.write_text("def clamp(x, lower, upper):\n    if lower >= upper: raise ValueError()\n"
                       "    return min(max(x, lower), upper)\ndef unrelated(x): return x\n")
        self.git("add",".")
        self.git("commit","-qm","base")
        src.write_text(src.read_text()+"def extra(x): return x + 1\n")
        rows = {r["symbol"]:r["state"] for r in self.review()}
        self.assertEqual(rows, {"clamp":"refuted", "extra":"unspecified"})

    def test_only_parameter_edit(self):
        src = self.root/"conversion.py"
        src.write_text("def convert(x: int): return 60*x\ndef unrelated(x): return x\n")
        cases = self.root/"test_conversion.py"
        cases.write_text("import pytest\nfrom conversion import convert\n"
            "@pytest.mark.parametrize('x, expected', [(0,0), (1,60), (2,120)])\n"
            "def test_convert(x, expected): assert convert(x) == expected\n")
        self.git("add",".")
        self.git("commit","-qm","base")
        cases.write_text(cases.read_text().replace("120","121"))
        rows = self.review()
        self.assertEqual([(r["symbol"],r["state"]) for r in rows], [("convert","refuted")])
        self.assertIn("row 3", rows[0]["clauses"][0]["text"])

    def test_unsaved_test_call_violation(self):
        sys.path.insert(0, str(ROOT))
        self.addCleanup(sys.path.remove, str(ROOT))
        from ap import contracts
        from ap.core import Project
        from ap.frontends import adapters
        db = Project(self.root, adapters())
        (self.root/"clock_api.py").write_text("def minutes(h: int, m: int): return 60*h + m\n")
        self.git("add", "clock_api.py")
        self.git("commit", "-qm", "clock")
        contracts.refresh(db, "clock_api.py")
        contracts.specify(db, "clock_api.py", "minutes", requires=["0 <= h < 24", "0 <= m < 60"])
        path = self.root/"test_legacy.py"
        path.write_text("import pytest\nfrom clock_api import minutes\n"
                        "@pytest.mark.parametrize('h,m,want', [(0,0,0), (9,60,600)])\n"
                        "def test_minutes(h,m,want): assert minutes(h,m) == want\n")
        rows = self.review()
        self.assertEqual([(r["symbol"], r["state"]) for r in rows], [("test_minutes", "refuted")])
        self.assertIn("row 2", rows[0]["clauses"][0]["note"])
        self.assertIsNone(contracts.load(db, path.name))
        path.write_text(path.read_text().replace("9,60,600", "10,0,600"))
        self.assertEqual(self.review(), [])

    def test_ignored(self):
        (self.root/"README.md").write_text("docs")
        (self.root/".gitignore").write_text("junk.py\n")
        (self.root/"junk.py").write_text("invalid")
        self.assertEqual(self.review(),[])
