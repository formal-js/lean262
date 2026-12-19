"""Regression tests for job delivery, print signalling and deferred module loading."""
from pathlib import Path
import subprocess
import sys
import tempfile


def check(runner):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)

        def write(name, source):
            path = folder / name
            path.write_text(source, encoding="utf-8")
            return str(path)

        install = write("install.js", "function pass(){print('Test262:AsyncTestComplete');}")
        empty = write("empty.js", "0;")
        write("cycle_FIXTURE.js", "export var x=42;export {x as y} from './cycle_FIXTURE.js';")
        write("broken_FIXTURE.js", "export var ;")
        write("present.js", "pass();")
        cases = [
            ("pass();", "completed"),
            ("Promise.resolve().then(pass);", "completed"),
            ("async function f(){await 1;pass();} f();", "completed"),
            ("Promise.reject(1).catch(pass);", "completed"),
            ("Promise.reject(1);pass();", "completed-unhandled-rejection"),
            ("Promise.reject(1);Promise.reject(2).catch(pass);", "completed-unhandled-rejection"),
            ("print('Test262:AsyncTestFailure: wrong');", "unexpected"),
            ("Promise.resolve();", "missing"),
            ("pass();Promise.resolve().then(pass);", "duplicate"),
            ("throw 0;", "throw"),
            ("let x;let x;", "syntax-error"),
            ("if(Date.now()<Date.now())pass();", "completed"),
            ("import('./cycle_FIXTURE.js').then(a=>import('./cycle_FIXTURE.js').then(b=>"
             "{if(a===b&&a.y===42)pass();}));", "completed"),
            ("import('./absent.js').catch(e=>{if(e instanceof TypeError)pass();});", "completed"),
            ("import('./broken_FIXTURE.js').catch(e=>{if(e instanceof SyntaxError)pass();});", "completed"),
            ("import('./present.js');", "pending"),
            ("import('../outside.js');", "pending"),
        ]
        rows = [(write(f"test{i}.js", src), status) for i, (src, status) in enumerate(cases)]
        inputs = "".join(f"script\t{path}\n" for path, _ in rows)
        expected = "".join(f"script\t{path}\t{status}\n" for path, status in rows)
        run = subprocess.run(runner + ["--test262-async", install, empty, empty],
                             text=True, input=inputs, stdout=subprocess.PIPE, check=True)
        if run.stdout != expected:
            raise AssertionError(f"Expected {expected!r}, observed {run.stdout!r}")
        print(f"{len(cases)} async Script outcomes verified")


if __name__ == "__main__":
    check(sys.argv[1:] or ["lean", "-s", "65536", "--run", "tools/RunRealm.lean"])
