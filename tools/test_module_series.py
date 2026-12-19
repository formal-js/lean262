"""Executable controls for entry identity, resolution and evaluation promises."""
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

        setup = write("setup.js", "let count=0; function check(x){if(!x)throw 0;}")
        empty = write("empty.js", "0;")
        write("a_FIXTURE.js", "count++;export let x=1; export function inc(){x++}")
        write("b_FIXTURE.js", "export let x=2;")
        write("star_FIXTURE.js", "export * from './a_FIXTURE.js'; export * from './b_FIXTURE.js';")
        write("cycle_FIXTURE.js", "import {x} from './cycle.js'; export function read(){return x;}")
        write("broken_FIXTURE.js", "export var ;")
        write("throw_FIXTURE.js", "throw 1;")
        write("data_FIXTURE.json", '{"x":42,"y":[true,null]}')
        write("bad_FIXTURE.json", '{"x":}')
        cases = [
            ("json", "import data from './data_FIXTURE.json' with { type:'json' };"
             "let ns=await import('./data_FIXTURE.json',{with:{type:'json'}});"
             "check(ns.default===data&&data.x===42&&data.y[0]);", "normal"),
            ("invalidJSON", "import './bad_FIXTURE.json' with {type:'json'};", "resolution-error"),
            ("bare", "let missing=false; try{await import('foo')} catch(e){missing=e instanceof TypeError}"
             "check(missing);", "normal"),
            ("wrongType", "import './a_FIXTURE.js';"
             "await import('./a_FIXTURE.js',{with:{type:'json'}});", "pending"),
            ("first", "check(count===0); count++;", "normal"),
            ("next", "check(count===0);", "normal"),
            ("self", "import * as self from './self.js'; export let x=2; check(self.x===x);", "normal"),
            ("cycle", "import {read} from './cycle_FIXTURE.js';export let x=3;check(read()===3);", "normal"),
            ("dynamic", "import * as ns from './a_FIXTURE.js';let other=await import('./a_FIXTURE.js');"
             "ns.inc();check(other===ns&&other.x===2&&count===1);", "normal"),
            ("tla", "check((await Promise.resolve(3))===3);", "normal"),
            ("suspend", "await new Promise(()=>{});", "pending"),
            ("throw", "throw 1;", "rejected"),
            ("tdz", "import {x as y} from './tdz.js'; check(y); export let x=1;", "rejected"),
            ("catch", "try { await Promise.reject(42) } catch(e) {check(e===42)}", "normal"),
            ("reject", "await Promise.reject(2);", "rejected"),
            ("unhandled", "Promise.reject(1);", "pending"),
            ("static", "import './throw_FIXTURE.js';", "rejected"),
            ("ambiguous", "import {x} from './star_FIXTURE.js';", "resolution-error"),
            ("missing", "import {y} from './a_FIXTURE.js';", "resolution-error"),
            ("absent", "import './not-here.js';", "resolution-error"),
            ("broken", "import './broken_FIXTURE.js';", "resolution-error"),
            ("unsupported", "import '../outside.js';", "pending"),
            ("syntax", "export const x;", "syntax-error"),
        ]
        rows = [(write(f"{name}.js", src), status) for name, src, status in cases]
        inputs = "".join(f"module\t{path}\n" for path, _ in rows)
        expected = [f"module\t{path}\t{status}" for path, status in rows]
        run = subprocess.run(runner + ["--test262-modules", setup, empty], check=True,
                             text=True, input=inputs, stdout=subprocess.PIPE)
        for want, got in zip(expected, run.stdout.splitlines(), strict=True):
            if got != want:
                raise AssertionError(f"Expected {want!r}, observed {got!r}")
        print(f"{len(cases)} Module outcomes verified")

        signal = write("signal.js", "function pass(){print('Test262:AsyncTestComplete');}")
        async_cases = [
            ("pass();", "completed"),
            ("await 0; pass();", "completed"),
            ("pass(); throw 1;", "throw"),
            ("pass(); await new Promise(()=>{});", "pending"),
            ("pass(); Promise.reject(1);", "completed-unhandled-rejection"),
            ("pass(); pass();", "duplicate"),
            ("await Promise.resolve();", "missing"),
            ("import d from './data_FIXTURE.json' with {type:'json'};"
             "import('./data_FIXTURE.json',{with:{type:'json'}}).then(ns=>{if(ns.default===d)pass()});",
             "completed"),
        ]
        rows = [(write(f"async{i}.js", src), status) for i, (src, status) in enumerate(async_cases)]
        inputs = "".join(f"module\t{path}\n" for path, _ in rows)
        expected = [f"module\t{path}\t{status}" for path, status in rows]
        run = subprocess.run(runner + ["--test262-async-modules", setup, empty, signal],
                             check=True, text=True, input=inputs, stdout=subprocess.PIPE)
        for want, got in zip(expected, run.stdout.splitlines(), strict=True):
            if got != want:
                raise AssertionError(f"Expected {want!r}, observed {got!r}")
        print(f"{len(async_cases)} async Module outcomes verified")

        negative_cases = [
            ("missing", "resolution/SyntaxError", "matched"),
            ("missing", "runtime/SyntaxError", "mismatch"),
            ("missing", "resolution/TypeError", "mismatch"),
            ("invalidJSON", "resolution/SyntaxError", "matched"),
            ("syntax", "resolution/SyntaxError", "mismatch"),
            ("tdz", "runtime/ReferenceError", "matched"),
            ("tdz", "resolution/ReferenceError", "mismatch"),
            ("tdz", "runtime/TypeError", "mismatch"),
            ("throw", "runtime/TypeError", "mismatch"),
            ("first", "runtime/Error", "mismatch"),
            ("extra", "runtime/TypeError", "pending"),
            ("fake", "runtime/TypeError", "unexpected"),
        ]
        write("extra.js", "Promise.reject(1);throw new TypeError();")
        write("fake.js", "throw { get constructor(){ throw new TypeError(); } };")
        inputs = "".join(f"module/{kind}\t{folder}/{name}.js\n" for name, kind, _ in negative_cases)
        expected = [f"module/{kind}\t{folder}/{name}.js\t{status}"
                    for name, kind, status in negative_cases]
        run = subprocess.run(runner + ["--test262-modules", setup, empty],
                             check=True, text=True, input=inputs, stdout=subprocess.PIPE)
        for want, got in zip(expected, run.stdout.splitlines(), strict=True):
            if got != want:
                raise AssertionError(f"Expected {want!r}, observed {got!r}")
        print(f"{len(negative_cases)} negative Module outcomes verified")


if __name__ == "__main__":
    check(sys.argv[1:] or ["lean", "-s", "65536", "--run", "tools/RunRealm.lean"])
