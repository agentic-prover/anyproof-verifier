from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from threading import Barrier, Lock
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import automatic, bindings, contracts, contract_harness
from ap.core import Project
from ap.frontends import adapters


class QueueTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        self.project = root / "repo"
        self.project.mkdir()
        env = patch.dict(os.environ, ANYPROOF_HOME=str(root / "cache"))
        env.start()
        self.addCleanup(env.stop)
        self.db = Project(self.project, adapters())
        self.path = self.project / "size.py"

    def fire(self, kind):
        return automatic.handle(self.db, dict(hook_event_name=kind, session_id="q",
                                cwd=str(self.project), tool_name="Bash"))

    def commit_source(self, source):
        self.path.write_text(source)
        for args in (["init", "-q"], ["add", self.path.name], ["-c", "user.name=QA", "-c",
                     "user.email=qa@example.invalid", "commit", "-qm", "original"]):
            subprocess.run(["git", *args], cwd=self.project, check=True)

    def test_transient_binary_removal(self):
        existing = self.project / "existing"
        existing.write_bytes(b"bin\x00")
        self.fire("SessionStart")
        cache = self.project / ".remaining.VKy8Pq" / "xcrun_db"
        cache.parent.mkdir()
        cache.write_bytes(b"cache\x00")
        self.fire("PostToolUse")
        cache.unlink()
        self.fire("PostToolUse")
        self.assertEqual(automatic.work(self.db)["attention"], 0)
        existing.unlink()
        self.fire("PostToolUse")
        self.assertTrue(automatic.itemfile(self.db, "existing").is_file())
        self.path.write_bytes(b"temp\x00")
        self.fire("PostToolUse")
        self.path.write_text("def size(n): return n + 1\n")
        self.fire("PostToolUse")
        self.path.unlink()
        self.fire("PostToolUse")
        row = automatic.load(automatic.itemfile(self.db, "size.py"), {})
        self.assertTrue(row["attention"])
        self.assertIn("Removed", row["details"][0])

    def test_edit_scope_preserves_callers_and_full_inventory(self):
        source = ("def legacy(x): return x\n"
                  "def helper(x): return x\n"
                  "def caller(x): return helper(x)\n")
        self.commit_source(source)
        self.path.write_text(source.replace("def helper(x): return x", "def helper(x): return x+1"))
        row = self.inspect()
        self.assertEqual(set(row["open_units"]), {"helper", "caller"})
        self.assertTrue(row["attention"])
        self.assertEqual(row["unchanged_unspecified_count"], 1)
        c = contracts.load(self.db, "size.py")
        self.assertIn("legacy", contracts.open_units(c))
        self.assertNotIn("legacy", row["contract_message"])
        with patch("ap.review.baseline", side_effect=ValueError):
            self.assertIs(automatic.focused_contract(self.db, c), c)
        self.path.write_text("constant = 1\n" + self.path.read_text())
        self.assertEqual(self.inspect()["unchanged_unspecified_count"], 0)

    def test_scope_for_new_test_import(self):
        self.path = self.project / "test_size.py"
        source = "from metrics import measure\ndef test_existing(): assert measure(1) == 3\n"
        self.commit_source(source)
        for imports, count in [("measure, doubled", 1), ("doubled, measure", 1),
                               ("measure, doubled as measure", 0),
                               ("other, doubled", 0), ("measure, test_hidden", 0)]:
            self.path.write_text(source.replace("import measure", "import " + imports)
                                 + "def test_new(): assert doubled(1) == 2\n")
            c, _ = contracts.refresh(self.db, self.path.name)
            view = automatic.focused_contract(self.db, c)
            self.assertEqual(len(c["units"]) - len(view["units"]), count, imports)
            self.assertIn("test_new", view["units"])

    def test_edit_scope_keeps_evidence_and_intent_separate(self):
        source = "def legacy(x): return x\n"
        self.commit_source(source)
        self.path.write_text(source + "def twice(x: int) -> int: return x * 2\n")
        c, _ = contracts.refresh(self.db, "size.py")
        scoped = automatic.focused_contract(self.db, c)
        self.assertEqual(set(scoped["units"]), {"twice"})
        self.assertTrue(automatic.needs(self.db, {"regression": True}, scoped))
        contracts.specify(self.db, "size.py", "legacy", requires=["x > 0"])
        c, _ = contracts.refresh(self.db, "size.py")
        self.assertIn("legacy", automatic.focused_contract(self.db, c)["units"])

    def test_contract_failure_without_hook(self):
        self.path.write_text("def accept(n: int): return n\n"
                             "def size(n: int): return accept(0)\n")
        contracts.refresh(self.db, "size.py")
        contracts.specify(self.db, "size.py", "accept", requires=["n > 0"], ensures=["positive"])
        current, _ = contracts.refresh(self.db, "size.py")
        self.assertEqual(contracts.state(current["units"]["size"]), "refuted")
        automatic.settle(self.db, "size.py")
        work = automatic.work(self.db)
        self.assertEqual(work["attention"], 1)
        self.assertEqual(work["items"][0]["contract_failures"], {"size": "refuted"})
        self.path.write_text(self.path.read_text().replace("accept(0)", "accept(1)"))
        contracts.refresh(self.db, "size.py")
        automatic.settle(self.db, "size.py")
        row = automatic.work(self.db)["items"][0]
        self.assertNotIn("contract_failures", row)
        self.assertTrue(row["attention"])  # unspecified and unchecked units still exist
        self.assertNotIn("refuted", row["details"][0])

    def test_touch_and_same_size_edit(self):
        self.path.write_text("def size(n): return n + 1\n")
        self.fire("SessionStart")
        before = self.path.stat()
        os.utime(self.path, ns=(before.st_atime_ns, before.st_mtime_ns + 3000000000))
        self.assertIsNone(self.fire("PostToolUse"))
        self.assertEqual(automatic.work(self.db)["total"], 0)
        touched = self.path.stat()
        time.sleep(0.05)        # Linux stamps files with a clock that ticks every few milliseconds
        self.path.write_text("def size(n): return n + 2\n")
        os.utime(self.path, ns=(touched.st_atime_ns, touched.st_mtime_ns))
        self.assertIn("size.py", str(self.fire("PostToolUse")))
        self.path.unlink()
        self.assertIn("Removed", str(self.fire("PostToolUse")))

    def test_no_digest_is_conservative(self):
        self.path.write_text("abc")
        original = automatic.snapshot(self.path, budget=[0])
        self.path.write_text("abc")
        # two writes within one tick of the file system's clock get the same time (about 4 ms on Linux)
        before = self.path.stat()
        os.utime(self.path, ns=(before.st_atime_ns, before.st_mtime_ns + 1000000000))
        self.assertFalse(automatic.same_content(original, automatic.snapshot(self.path)))
        self.assertFalse(automatic.same_content(original, None))

    def prepare(self):
        self.path.write_text("def clamp(x, lower, upper):\n"
            "    if lower > upper: raise ValueError()\n"
            "    return min(max(x, lower), upper)\n"
            "def size(n: int):\n    return clamp(n, 1, 100)\n")
        contracts.refresh(self.db, self.path)
        contracts.specify(self.db, self.path, "clamp", requires=["lower <= upper"],
                          ensures=["nearest value"])
        contracts.specify(self.db, self.path, "size", ensures=["result >= 1"])
        return contract_harness.build(self.db, self.path, "size")

    def inspect(self):
        return automatic.inspect_change(self.db, "size.py", time.monotonic()+10)

    def composed(self, upper="count - 1"):
        (self.project / "bounds.py").write_text(
            "def clamp(x, lower, upper):\n    if lower > upper: raise ValueError()\n"
            "    return min(max(x, lower), upper)\n")
        contracts.refresh(self.db, "bounds.py")
        contracts.specify(self.db, "bounds.py", "clamp", requires=["lower <= upper"])
        self.path.write_text("from bounds import clamp\n"
            "def clamp_index(index: int, count: int):\n    if count <= 0: return -1\n"
            f"    return clamp(index, 0, {upper})\n")
        return self.inspect()

    def test_composed_feedback(self):
        row = self.composed()
        text = " ".join(row["details"])
        self.assertIn("proved 4 return rules", text)
        self.assertIn("standalone integer check incomplete", text)
        self.assertIn("Review inferred intent", text)
        self.assertEqual(row["review_intent"], ["clamp_index"])
        self.assertNotIn("construct a native", text)
        self.assertFalse(row["attention"])
        automatic.save(automatic.itemfile(self.db, "size.py"), row)
        contracts.specify(self.db, "size.py", "clamp_index", ensures=["count > 0 or result == -1"])
        automatic.settle(self.db, "size.py")
        now = automatic.work(self.db)["items"][0]
        self.assertIn("proved 5 return rules", now["details"][0])
        self.assertNotIn("proved 4 return rules", " ".join(now["details"]))

    def test_review_reminder_tracks_each_confirmation(self):
        from ap import daily
        row = self.composed()
        automatic.save(automatic.itemfile(self.db, "size.py"), row)
        clauses = contracts.load(self.db, "size.py")["units"]["clamp_index"]["clauses"]
        self.assertEqual(len(clauses), 4)
        for i, clause in enumerate(clauses):
            daily.confirm(self.db, "size.py", "clamp_index", clause["text"])
            updated = automatic.work(self.db)["items"][0]
            self.assertEqual(bool(updated["review_intent"]), i < 3)
            self.assertEqual("Review inferred intent" in updated["details"][0], i < 3)
            self.assertIn("proved 4 return rules", updated["details"][0])

    def test_counterexample_precedes_scope_notice(self):
        row = self.composed("count")
        self.assertTrue(row["attention"])
        self.assertIn("refuted", row["details"][0])
        self.assertIn("returned", row["details"][0])
        self.assertIn("standalone integer check", " ".join(row["details"][1:]))

    def test_composed_checks_keep_standalone_pin(self):
        self.path.write_text("def increment(x): return x + 1\n")
        self.db.pin("size.py")
        baseline = self.db.record("size.py").read_bytes()
        row = self.composed()
        self.assertTrue(row["baseline_incomplete"])
        self.assertTrue(row["attention"])
        self.assertIn("Pinned baseline could not be verified", " ".join(row["details"]))
        self.assertEqual(self.db.record("size.py").read_bytes(), baseline)

    def test_stale_direct_refresh_without_hook(self):
        self.composed()
        original = self.path.read_text()
        self.path.write_text(original.replace("return clamp", "print(index)\n    return clamp"))
        contracts.refresh(self.db, "size.py")
        automatic.settle(self.db, "size.py")
        work = automatic.work(self.db)
        self.assertEqual(work["attention"], 1)
        self.assertIn("stale", work["items"][0]["details"][0])
        self.path.write_text(original)
        contracts.refresh(self.db, "size.py")
        automatic.settle(self.db, "size.py")
        work = automatic.work(self.db)
        self.assertEqual(work["attention"], 0)
        self.assertEqual(work["items"][0]["review_intent"], ["clamp_index"])

    def test_refresh_before_edit_hook(self):
        row = self.composed()
        row["evidence"]["recipe:prior:clip"] = dict(status="command_failed")
        automatic.save(automatic.itemfile(self.db, "size.py"), row)
        self.path.write_text(self.path.read_text().replace("count - 1", "count"))
        contracts.refresh(self.db, "size.py")
        automatic.settle(self.db, "size.py")
        item = automatic.work(self.db)["items"][0]
        self.assertEqual(item["sha256"], contracts.load(self.db, "size.py")["sha256"])
        self.assertTrue(item["attention"])
        self.assertIn("refuted", item["details"][0])
        self.assertNotIn("proved 4 return rules", str(item))
        self.assertEqual(item["unresolved_checks"], ["recipe:prior"])
        self.assertEqual(self.inspect()["unresolved_checks"], ["recipe:prior"])

    def test_stale_composition_not_counted(self):
        self.composed()
        (self.project / "bounds.py").write_text("def clamp(x, lower, upper): return x\n")
        row = self.inspect()
        self.assertTrue(row["attention"])
        self.assertNotIn("proved 4 return rules", " ".join(row["details"]))

    def test_proved_search(self):
        generated = self.prepare()
        key = "recipe:contract_size"
        row = self.inspect()
        self.assertNotIn("covered_by_proof", row)
        self.assertEqual(row["remaining"], [key])  # Model evidence cannot discharge a generated check.
        self.assertTrue(row["attention"])  # prose remains unchecked
        file = self.project / generated["harness"]
        file.write_text(file.read_text() + "# local edit\n")
        self.assertEqual(self.inspect()["remaining"], [key])

    def test_failed_and_pinned(self):
        self.prepare()
        key = "recipe:contract_size"
        pin = bindings.directory(self.db) / "contract_size.json"
        pin.parent.mkdir(exist_ok=True)
        pin.write_text("{}")
        self.assertEqual(self.inspect()["remaining"], [key])
        pin.unlink()
        previous = self.inspect()
        previous["evidence"][key+":size"] = dict(status="command_failed")
        for _ in range(2):
            automatic.save(automatic.itemfile(self.db, "size.py"), previous)
            previous = self.inspect()
            self.assertEqual(previous["remaining"], [key])

    def test_missing_failed_recipe_stays_visible(self):
        made = self.prepare()
        previous = self.inspect()
        key = "recipe:contract_size"
        previous["evidence"][key+":size"] = dict(status="command_failed")
        (self.project / made["recipe"]).unlink()
        for _ in range(2):
            automatic.save(automatic.itemfile(self.db, "size.py"), previous)
            previous = self.inspect()
            self.assertTrue(previous["attention"])
            self.assertEqual(previous["unresolved_checks"], [key])
            self.assertIn("missing or invalid", " ".join(previous["details"]))

    def test_manual_recipe_is_never_silenced(self):
        made = self.prepare()
        path = self.project / made["recipe"]
        data = json.loads(path.read_text())
        data["argv"].append("custom")
        path.write_text(json.dumps(data))
        self.assertEqual(self.inspect()["remaining"], ["recipe:contract_size"])

    def test_preserve_customized_generated_files(self):
        made = self.prepare()
        for key in ("recipe", "harness"):
            path = self.project / made[key]
            before = path.read_bytes()
            if key == "recipe":
                data = json.loads(before)
                data["dependencies"] = ["custom.py"]
                edited = json.dumps(data).encode()
            else:
                edited = before + b"# keep this custom assertion\n"
            path.write_bytes(edited)
            with self.assertRaisesRegex(ValueError, "preserved"):
                contract_harness.build(self.db, self.path, "size")
            self.assertEqual(path.read_bytes(), edited)
            path.write_bytes(before)
        contracts.specify(self.db, self.path, "size", ensures=["result <= 99"])
        contract_harness.build(self.db, self.path, "size")
        self.assertIn("99", path.read_text())

    def test_parallel_solver_sessions(self):
        # Detect overlap before entering the native solver. Two simultaneous
        # contexts in the same process used to corrupt an unrelated later check.
        from ap import examples, planner
        paths = ["one.py", "two.py", "three.py", "four.py"]
        for name in paths:
            (self.project/name).write_text("def f(x: int): return x + 1\n")
            contracts.specify(self.db, name, "f", ensures=["result == x + 1"])
        start, lock = Barrier(len(paths)), Lock()
        active = calls = 0
        def observe(fn):
            def checked(*args, **kwargs):
                nonlocal active, calls
                with lock:
                    active += 1
                    calls += 1
                    self.assertEqual(active, 1, "concurrent access to the solver context")
                try:
                    time.sleep(0.015)
                    return fn(*args, **kwargs)
                finally:
                    with lock:
                        active -= 1
            return checked
        def run(name):
            start.wait(timeout=5)
            if name == "one.py":
                return planner.plan(self.db, name, "f", "result == x + 1")["status"] == "proved"
            if name == "two.py":
                return self.db.check(name)["status"] == "checked"
            return bool(contract_harness.build(self.db, name, "f")["recipe"])
        backend = self.db.backends[".py"]
        with patch.object(examples, "infer", observe(examples.infer)), \
             patch.object(backend, "analyze", observe(backend.analyze)), \
             ThreadPoolExecutor(max_workers=len(paths)) as pool:
            self.assertTrue(all(pool.map(run, paths)))
        self.assertGreaterEqual(calls, len(paths))
        self.assertEqual(self.db.check(paths[0])["status"], "checked")

    def test_parallel_same_name(self):
        names = ["api.py", "ui.py"]
        for name in names:
            (self.project/name).write_text("def normalize(x: int) -> int: return x\n")
            contracts.refresh(self.db, name)
            contracts.specify(self.db, name, "normalize", ensures=["result == x"])
        def generate(name):
            return contract_harness.build(self.db, name, "normalize")
        with ThreadPoolExecutor(max_workers=2) as pool:
            both = list(pool.map(generate, names))
        self.assertNotEqual(both[0]["recipe"], both[1]["recipe"])
        for name, made in zip(names, both):
            path = self.project / made["recipe"]
            self.assertEqual(json.loads(path.read_text())["source"], name)
            self.assertIn(repr(name), (self.project / made["harness"]).read_text())
            self.assertEqual(generate(name)["recipe"], made["recipe"])

    def test_pinned_generation_and_manual_recipe(self):
        made = self.prepare()
        recipe = self.project / made["recipe"]
        harness = self.project / made["harness"]
        before = recipe.read_bytes(), harness.read_bytes()
        pin = bindings.directory(self.db) / recipe.name
        pin.parent.mkdir(exist_ok=True)
        pin.write_text("{}")
        contracts.specify(self.db, self.path, "size", ensures=["result <= 100"])
        with self.assertRaisesRegex(ValueError, "pinned check"):
            contract_harness.build(self.db, self.path, "size")
        self.assertEqual(before, (recipe.read_bytes(), harness.read_bytes()))
        pin.unlink()
        recipe.write_text('{"custom":true}')
        with self.assertRaisesRegex(ValueError, "manual recipe"):
            contract_harness.build(self.db, self.path, "size")
        self.assertEqual(recipe.read_text(), '{"custom":true}')

    def test_a_write_with_the_same_size_and_times_is_noticed(self):
        path = self.project / "tick.py"
        path.write_text("value=1")
        first = automatic.snapshot(path)
        times = path.stat()
        path.write_text("value=2")
        os.utime(path, ns=(times.st_atime_ns, times.st_mtime_ns))
        real = automatic.meta
        with patch.object(automatic, "meta", lambda p: [7, times.st_mtime_ns, times.st_ctime_ns, times.st_ino]):
            self.assertFalse(automatic.same_content(first, automatic.snapshot(path, first)))
        path.write_text("value=1")
        self.assertTrue(automatic.same_content(first, automatic.snapshot(path, first)), "a touch is no edit")
        self.assertEqual(4, len(real(path)))

    def test_dependency_invalidates_target(self):
        made = self.prepare()
        dep = self.project / "dep.py"
        dep.write_text("value=1")
        path = self.project / made["recipe"]
        data = json.loads(path.read_text())
        data["dependencies"] = ["dep.py"]
        path.write_text(json.dumps(data))
        self.fire("SessionStart")
        dep.write_text("value=2")
        self.fire("PostToolUse")
        pending = {row["path"] for row in automatic.work(self.db)["items"] if row["attention"]}
        self.assertEqual(pending, {"dep.py", "size.py"})
