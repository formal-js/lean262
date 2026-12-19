"""Exercise the parallel pool with a scripted runner process."""
from pathlib import Path
import sys
import tempfile
import textwrap
import unittest

if __package__:
    from . import test262_pool as pool
else:
    import test262_pool as pool


FAKE = textwrap.dedent("""
    import os, sys, time
    log, setup = sys.argv[1], sys.argv[2]
    for line in sys.stdin:
        label = line.rstrip("\\n")
        with open(log, "a") as f:
            f.write(f"{os.getpid()}\\t{setup}\\t{label}\\n")
        if label == "ready\\t-":
            status = "ready" if setup != "broken" else "throw"
        else:
            name = label.split("\\t")[1]
            if name.startswith("slow"):
                time.sleep(5)
            if name.startswith("crash"):
                sys.exit(1)
            status = name.split("-")[0] if name.split("-")[0] in {"normal", "throw"} else "normal"
        print(f"{label}\\t{status}", flush=True)
""")


class PoolTests(unittest.TestCase):
    def run_pool(self, tasks, jobs, timeout=2):
        results = []
        pool.run(tasks, jobs, timeout, 5, lambda task, status, seconds: results.append((task[1], status)))
        return dict(results)

    def test_profiles_order_and_outcomes(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "log"
            script = Path(tmp) / "fake.py"
            script.write_text(FAKE)

            def profile(name, handshake=True):
                return pool.Profile(name, [sys.executable, str(script), str(log), name],
                                    {"normal", "throw", "ready"}, "normal", handshake)

            a, b, broken, bare = profile("a"), profile("b"), profile("broken"), profile("bare", False)
            tasks = [(a, f"normal-{i}", "script", 0.1) for i in range(6)]
            tasks += [(a, "first", "script", 9.0), (b, "throw-1", "strict", 0.1), (b, "slow", "script", 0.1),
                      (a, "crash", "script", 0.1), (broken, "x", "script", 0.1), (broken, "y", "script", 0.1),
                      (broken, "z", "script", 0.1), (bare, "normal-b", "script", 0.1)]
            results = self.run_pool(tasks, 2)
            self.assertEqual(results.pop("throw-1"), "throw")
            self.assertEqual(results.pop("slow"), "timeout")
            self.assertEqual(results.pop("crash"), "runner-error")
            self.assertEqual({results.pop(k) for k in "xyz"}, {"setup-error"})
            self.assertEqual(set(results.values()), {"normal"})
            self.assertEqual(len(results), 8)
            lines = [line.split("\t") for line in log.read_text().splitlines()]
            # The estimated slowest mode of the largest profile is requested first.
            requests = [l[1:] for l in lines if l[2:] != ["ready", "-"]]
            self.assertIn(["a", "script", "first"], requests[:2])
            # Every request reached a process started for its own profile.
            for pid, setup, *label in lines:
                if label != ["ready", "-"] and setup != "bare":
                    name = label[1]
                    owner = {"x": "broken", "y": "broken", "z": "broken", "throw-1": "b", "slow": "b"}
                    self.assertEqual(setup, owner.get(name, "a"))
            # After two failed loads the broken profile is not retried. Loads already
            # under way on other threads may still finish: at most attempts + jobs - 1.
            self.assertIn(sum(1 for l in lines if l[1] == "broken"), {2, 3})
            # The profile without a handshake receives no ready request.
            self.assertNotIn(["bare", "ready", "-"], [l[1:] for l in lines])
            # A process is reused across modes of one profile.
            self.assertLess(len({l[0] for l in lines if l[1] == "a"}), 7)

    def test_estimates_and_keys(self):
        with tempfile.TemporaryDirectory() as tmp:
            table = Path(tmp) / "t.tsv"
            table.write_text("mode\tpath\tstatus\tseconds\n"
                             "script\t.git/x/test/language/a.js\tnormal\t2.5\n"
                             "script\t/other/test/language/a.js\ttimeout\t120\n")
            estimates = pool.read_estimates([table])
            self.assertEqual(estimates, {("script", "language/a.js"): 120.0})
            self.assertEqual(pool.test_key("strict", Path("s/test/built-ins/Map/x.js")),
                             ("strict", "built-ins/Map/x.js"))


if __name__ == "__main__":
    unittest.main()
