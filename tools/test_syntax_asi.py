"""Exercise automatic insertion with unmodified source and the native parser."""
from pathlib import Path
import subprocess
import sys
import tempfile


def check(command):
    pairs = [
        ("if (x) let\n[y] = z;", "rejected"),
        ("if (x) let/*\r\n*/[y] = z;", "rejected"),
        ("label: let\u2028[y] = z;", "rejected"),
        ("while (x) let// comment\n[y] = z;", "rejected"),
        ("function f() { if (x) let\n[y] = z; }", "rejected"),
        ("if (x) let;\n[y] = z;", "accepted"),
        ("if (x) var let\n[y] = z;", "accepted"),
        ("var let\n[y] = z;", "accepted"),
        ("let\n[y] = z;", "accepted"),
        ("if (x) let\n: [y] = z;", "accepted"),
        ("async\nof;", "accepted"),
        ("using\nof;", "accepted"),
        ("async\nfunction f() {}", "accepted"),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        rows = []
        for index, (source, expected) in enumerate(pairs):
            path = Path(tmp) / f"{index}.js"
            path.write_bytes(source.encode("utf-8"))
            rows.append(f"script\t{path}")
        run = subprocess.run(command + ["--syntax-files"], input="\n".join(rows) + "\n",
                             capture_output=True, text=True, check=True)
        results = run.stdout.splitlines()
        if len(rows) != len(results):
            raise AssertionError((results, run.stderr))
        failed = [(source, expected, line) for (source, expected), row, line in zip(pairs, rows, results)
                  if line != row + "\t" + expected]
        if failed:
            raise AssertionError(failed)
        print(f"{len(rows)} lookahead and insertion cases verified")


if __name__ == "__main__":
    check(sys.argv[1:] or ["lean", "-s", "65536", "--run", "tools/RunRealm.lean"])
