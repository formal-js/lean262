"""Exercise test selection, setup failures, and the synchronous result protocol."""
import collections
import contextlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock

if __package__:
    from . import test262_runtime as driver
else:
    import test262_runtime as driver


class RuntimeTests(unittest.TestCase):
    def test_selection(self):
        tests = {
            "both": "", "strict": "flags: [onlyStrict]", "script": "flags: [generated, noStrict]",
            "promise": "flags: [async]", "module": "flags: [module]", "raw": "flags: [raw]",
            "host": "description: $262", "more": "includes: [compareArray.js]",
            "later": "negative:\n  phase: runtime\n  type: TypeError",
            "early": "negative:\n  phase: parse\n  type: SyntaxError",
            "special": "flags: [CanBlockIsTrue]", "test_FIXTURE": "",
        }
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for name, fields in tests.items():
                (folder / (name + ".js")).write_text(f"/*---\n{fields}\n---*/\n1;")
            excluded = collections.Counter()
            self.assertCountEqual([(p.stem, mode) for p, mode in driver.selection(folder, excluded)],
                                  [("both", "script"), ("both", "strict"),
                                   ("strict", "strict"), ("script", "script"),
                                   ("special", "script"), ("special", "strict")])
            self.assertEqual(dict(excluded), {"async": 2, "module": 1, "raw": 1, "host": 2,
                                              "includes": 2, "other-negative": 2})
            # CanBlockIsTrue needs AgentCanSuspend() true, which the default host provides.
            self.assertCountEqual([(p.stem, mode) for p, mode in driver.selection(folder, collections.Counter(),
                                                                             can_suspend=False)],
                                  [])
            raw = list(driver.selection(folder, collections.Counter(), raw_only=True))
            self.assertEqual([(p.stem, mode) for p, mode in raw], [("raw", "script")])

    def test_realms_selection(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for name, body in {"child": "$262.createRealm().global", "current": "$262 . global",
                               "eval": "$262.evalScript('1')", "detach": "$262.detachArrayBuffer(b)",
                               "mixed": "$262.createRealm(); $262.gc()", "prefix": "$262.globalX",
                               "async": "$262.global; $DONE()", "ordinary": "Object"}.items():
                (folder / (name + ".js")).write_text(f"/*---\n---*/\n{body};")
            excluded = collections.Counter()
            rows = list(driver.selection(folder, excluded, realms=True))
            self.assertCountEqual([(p.stem, mode) for p, mode in rows],
                                  [(k, m) for k in ["child", "current", "eval", "detach"] for m in ["script", "strict"]])
            self.assertEqual(excluded, {"other-host-api": 4, "host": 2, "no-realm-api": 2})

    def test_detach_helper(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            path = folder / "detach.js"
            path.write_text("/*---\nincludes: [detachArrayBuffer.js]\n---*/\n$DETACHBUFFER(b)")
            args = {"helpers": ("detachArrayBuffer.js",)}
            excluded = collections.Counter()
            self.assertEqual(list(driver.selection(folder, excluded, **args)), [])
            self.assertEqual(excluded, {"host": 2})
            self.assertEqual(list(driver.selection(folder, excluded, realms=True, **args)),
                             [(path, "script"), (path, "strict")])

    def test_subtree_selection(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for name in ["Map", "Set", "WeakMap", "WeakSet", "Array"]:
                sub = folder / name / "prototype"
                sub.mkdir(parents=True)
                for i in range(2):
                    (sub / f"{i}.js").write_text("/*---\n---*/\n1;")
            selected = ["Set", "Map", "Set", "WeakMap", "WeakSet"]
            complete = list(driver.selection(folder, collections.Counter()))
            filtered = list(driver.selection(folder, collections.Counter(), subtrees=selected))
            self.assertEqual(filtered, [(p, m) for p, m in complete if p.parent.parent.name in selected])
            self.assertEqual(len(filtered), 16)

    def test_ordered_helpers(self):
        self.assertEqual(driver.required_helpers(b"description: includes: [helper.js]"), ())
        self.assertEqual(driver.required_helpers(b"includes: []"), ())
        self.assertEqual(driver.required_helpers(b"includes: [a.js, b.js]\r\n"), ("a.js", "b.js"))
        for value in [b"a.js", b"[../a.js]", b"[a.js,]", b"\n  - a.js",
                      b"[a.js]\nincludes: [b.js]", b"[a.js,\n b.js]"]:
            self.assertIsNone(driver.required_helpers(b"includes: " + value))
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for i, fields in enumerate(["", "includes: [a.js]", "includes: [a.js, b.js]",
                                        "includes: [b.js, a.js]", "includes: [a.js,]"]):
                (folder / f"{i}.js").write_text(f"/*---\n{fields}\n---*/\n1;")
            excluded = collections.Counter()
            selected = list(driver.selection(folder, excluded, helpers=("a.js", "b.js")))
            self.assertCountEqual(selected, [(folder / "2.js", m) for m in ("script", "strict")])
            self.assertEqual(dict(excluded), {"includes": 8})

    def test_module_selection(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for i, fields in enumerate(["flags: [module]", "flags: [module, async]",
                                        "flags: [module]\nincludes: [helper.js]", "",
                                        "flags: [module]\nnegative:\n  phase: resolution\n  type: SyntaxError"]):
                (folder / f"{i}.js").write_text(f"/*---\n{fields}\n---*/\nexport {{}};")
            excluded = collections.Counter()
            selected = list(driver.selection(folder, excluded, module=True))
            self.assertEqual(selected, [(folder / "0.js", "module")])
            self.assertEqual(dict(excluded), {"async": 1, "includes": 1, "script": 2, "other-negative": 1})

            selected = list(driver.selection(folder, collections.Counter(), module=True, asynchronous=True))
            self.assertEqual(selected, [(folder / "1.js", "module")])
            selected = list(driver.selection(folder, collections.Counter(), module=True, negative=True))
            self.assertEqual(selected, [(folder / "4.js", "module/resolution/SyntaxError")])

    def test_phase_and_constructor(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for phase, typ in [("runtime", "Test262Error"), ("resolution", "SyntaxError"),
                               ("parse", "SyntaxError")]:
                (folder / (phase + ".js")).write_text(
                    f"/*---\nnegative:\n  phase: {phase}\n  type: {typ}\n---*/\n1;")
            selected = list(driver.selection(folder, collections.Counter(), negative=True))
            self.assertEqual([mode for _, mode in selected],
                             ["script/Test262Error", "strict/Test262Error"])
            self.assertEqual(self.execute(["ready", "matched"], 1, True)[0], 0)
            for response in ["mismatch", "throw", "syntax-error", "normal"]:
                self.assertEqual(self.execute(["ready", response], 1, True)[0], 1)

    def test_async_selection_and_status(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for i, fields in enumerate(["flags: [async]", "flags: [module, async]",
                                        "flags: [async]\nincludes: [helper.js]", ""]):
                (folder / f"{i}.js").write_text(f"/*---\n{fields}\n---*/\n$DONE();")
            excluded = collections.Counter()
            selected = list(driver.selection(folder, excluded, asynchronous=True))
            self.assertEqual(selected, [(folder / "0.js", "script"), (folder / "0.js", "strict")])
            self.assertEqual(dict(excluded), {"module": 1, "includes": 2, "sync": 2})
        for status in driver.STATUSES:
            code = self.execute(["ready", status], 1, asynchronous=True)[0]
            self.assertEqual(code, 0 if status == "completed" else 1)

    def execute(self, statuses, count, negative=False, asynchronous=False):
        worker = Mock(process=None)
        answers = iter(statuses)

        def check(label, timeout):
            reply = next(answers)
            worker.process = None if reply == "timeout" else True
            return reply

        worker.check.side_effect = check
        out, errors, timings = io.StringIO(), io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(errors):
            code = driver.execute(worker, [(Path(str(i)), "script") for i in range(count)],
                                  15, 60, timings, negative, asynchronous)
        return code, worker.check.call_args_list, timings.getvalue().splitlines()[1:]

    def test_setup_is_never_a_pass(self):
        for status in ["timeout", "runner-error", "normal", "throw"]:
            code, calls, times = self.execute([status], 1)
            self.assertEqual(code, 2)
            self.assertEqual(len(calls), 1)
            self.assertFalse(times)

    def test_restart_and_success(self):
        code, calls, times = self.execute(["ready", "normal", "timeout", "ready", "normal"], 3)
        self.assertEqual(code, 1)
        self.assertEqual([c[0] for c in calls], [("ready\t-", 60), ("script\t0", 15),
                          ("script\t1", 15), ("ready\t-", 60), ("script\t2", 15)])
        self.assertEqual([t.split("\t")[2] for t in times], ["normal", "timeout", "normal"])
        self.assertEqual(self.execute(["ready", "normal", "normal"], 2)[0], 0)

    def test_unexpected_results_fail(self):
        for status in sorted(driver.STATUSES - {"normal"}):
            self.assertEqual(self.execute(["ready", status], 1)[0], 1)


if __name__ == "__main__":
    unittest.main()
