"""Protocol tests using a Python line reader, without evaluating JavaScript."""
import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

if __package__:
    from . import test262_syntax as driver
else:
    import test262_syntax as driver


READER = r"""
import sys
import time
for request in sys.stdin:
    label = request[:-1]
    if label.endswith("partial"):
        sys.stdout.write(label)
        sys.stdout.flush()
        time.sleep(20)
    elif label.endswith("crash"):
        sys.exit(5)
    elif label.endswith("wrong"):
        print("script\twrong\taccepted")
    elif label.endswith("bad"):
        print(label + "\tunknown")
    else:
        if label.endswith("slow.js"):
            time.sleep(0.1)
        print(label + "\taccepted")
"""


class SyntaxTests(unittest.TestCase):
    def setUp(self):
        patch = mock.patch.object(driver, "RUNNER", [sys.executable, "-u", "-c", READER])
        patch.start()
        self.addCleanup(patch.stop)
        self.worker = driver.SyntaxWorker()
        self.addCleanup(self.worker.close)

    def test_reuse_and_shutdown(self):
        self.assertEqual(self.worker.check("script\tα.js", 5), "accepted")
        proc = self.worker.process
        self.assertEqual(self.worker.check("strict\tα.js", 5), "accepted")
        self.assertIs(self.worker.process, proc)
        self.worker.close()
        self.assertEqual(proc.returncode, 0)
        self.assertTrue(proc.stdin.closed and proc.stdout.closed)

    def test_failure_discards_stream(self):
        for suffix in ["partial", "crash", "wrong", "bad"]:
            with self.subTest(suffix=suffix):
                self.assertEqual(self.worker.check("module\tpass", 5), "accepted")
                old = self.worker.process
                timeout = suffix == "partial"
                actual = self.worker.check("module\t" + suffix, 0.2 if timeout else 5)
                self.assertEqual(actual, "timeout" if timeout else "runner-error")
                self.assertIsNotNone(old.returncode)
                self.assertIsNone(self.worker.process)
                self.assertEqual(self.worker.check("script\tnext", 5), "accepted")
                self.assertIsNot(self.worker.process, old)

    def test_browser_syntax(self):
        for opts, prefix in [([], ["lean", "--run", "tools/RunRealm.lean"]),
                             (["--runner", "/tmp/ecma-run"], ["/tmp/ecma-run"])]:
            argv = ["test262_syntax.py", ".", "--kind", "positive", "--reuse", "--annex-b", *opts]
            with self.subTest(opts=opts), mock.patch.object(sys, "argv", argv), \
                    mock.patch.object(driver, "RUNNER", ["lean", "--run", "tools/RunRealm.lean", "--syntax-files"]), \
                    mock.patch.object(driver, "cases", return_value=[(Path("case.js"), "script")]), \
                    mock.patch.object(driver, "SyntaxWorker") as worker, \
                    contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
                worker.return_value.check.return_value = "accepted"
                self.assertEqual(driver.main(), 0)
                worker.assert_called_once_with([*prefix, "--test262-annex-b", "--syntax-files"])

    def test_empty_selection(self):
        err = io.StringIO()
        with mock.patch.object(driver, "cases", return_value=[]), contextlib.redirect_stderr(err), \
                mock.patch.object(sys, "argv", ["test262_syntax.py", ".", "--kind", "positive"]), \
                self.assertRaises(SystemExit) as exc:
            driver.main()
        self.assertEqual(exc.exception.code, 2)
        self.assertIn("empty selection", err.getvalue())

    def test_output_order_and_timings(self):
        rows = [(Path("slow.js"), "script"), (Path("first.js"), "strict"),
                (Path("last.js"), "module")]
        expected = [f"{mode}\t{path}\taccepted" for path, mode in rows]
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(driver, "cases", return_value=rows):
            timings = Path(tmp) / "timings.tsv"
            for switches in [[], ["--reuse", "--timings", str(timings)]]:
                out, err = io.StringIO(), io.StringIO()
                argv = ["test262_syntax.py", tmp, "--kind", "positive", "--jobs", "2"] + switches
                with mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out), \
                        contextlib.redirect_stderr(err):
                    self.assertEqual(driver.main(), 0)
                self.assertEqual(out.getvalue().splitlines(), expected)
                self.assertEqual(err.getvalue(), "Expected accepted, observed {'accepted': 3}\n")
            header, *lines = timings.read_text().splitlines()
            self.assertEqual(header, "mode\tpath\tstatus\tseconds")
            self.assertEqual([line.rsplit("\t", 1)[0] for line in lines], expected)
            self.assertTrue(all(float(line.rsplit("\t", 1)[1]) > 0 for line in lines))


if __name__ == "__main__":
    unittest.main()
