"""Exercise realm initialization, recursive host calls and per-Script isolation."""
from pathlib import Path
import subprocess
import sys
import tempfile


def check(runner):
    with tempfile.TemporaryDirectory() as tmp:
        def source(name, code):
            path = Path(tmp) / (name + ".js")
            path.write_text(code, encoding="utf-8")
            return str(path)

        first = source("first", "let original = globalThis;")
        second = source("second", "let make = $262.createRealm;")
        nested = source("nested", """
            if ($262.global !== original || Object.keys(original).includes("$262")) throw 1;
            const a = make(), b = make(), c = a.createRealm();
            const x = a.global, y = b.global, z = c.global;
            if (x.$262 !== a || z.$262 !== c || y.$262 !== b) throw 2;
            if (Object.getPrototypeOf(a) !== x.Object.prototype) throw 3;
            if (x.Object === Object || x.Object === y.Object || z.Object === x.Object) throw 4;
            if (x.Symbol.iterator !== Symbol.iterator || y.Symbol.for("x") !== z.Symbol.for("x")) throw 5;
            if (x.Function("return this")() !== x || globalThis !== original) throw 6;
            if (x.Array.prototype === Array.prototype || y.Array.prototype === z.Array.prototype) throw 7;
            if (original.mark !== undefined) throw 8;
            original.mark = 123;
        """)
        foreign = source("foreign", """
            let other = $262.createRealm().global;
            let C = new other.Function();
            C.prototype = null;
            let value = Reflect.construct(Map, [], C);
            if (Object.getPrototypeOf(value) !== other.Map.prototype) throw 1;
            if (Object.getPrototypeOf(new Map()) !== Map.prototype) throw 2;
        """)
        evaluation = source("evaluation", """
            const child = $262.createRealm();
            const x = child.global;
            const run = child.evalScript;
            Object.defineProperty(run, "name", {value: "createRealm"});
            if (run.call(null, "let privateBinding = 20; 42;") !== 42) throw 1;
            if (run("privateBinding * 2") !== 40 || typeof privateBinding !== "undefined") throw 2;
            if (run("") !== undefined || run("this") !== x) throw 3;
            try { run("const = 0;"); throw 4; }
            catch (e) { if (Object.getPrototypeOf(e) !== x.SyntaxError.prototype) throw 5; }
            x.reason = {};
            try { run("throw reason"); throw 6; }
            catch (e) { if (e !== x.reason) throw 7; }
            if ($262.evalScript("globalThis") !== original) throw 8;
        """)
        detach = source("detach", """
            const child = $262.createRealm();
            const local = new ArrayBuffer(12);
            const other = new child.global.ArrayBuffer(9);
            const view = new Uint8Array(other);
            child.detachArrayBuffer(local);
            $262.detachArrayBuffer(other);
            if (local.byteLength !== 0 || other.byteLength !== 0 || view.length !== 0) throw 1;
            if (!local.detached || !other.detached) throw 2;
        """)
        throws = source("throws", "throw new ($262.createRealm().global.TypeError)();")
        pending = source("pending", "$262.createRealm().global.Promise.resolve().then(()=>1);")
        rows = [("strict", evaluation, "normal"), ("script", detach, "normal"),
                ("script", nested, "normal"), ("strict", nested, "normal"),
                ("strict", foreign, "normal"), ("script", throws, "throw"),
                ("script", pending, "pending")]
        inputs = "".join(f"{mode}\t{path}\n" for mode, path, _ in rows)
        expected = "".join(f"{mode}\t{path}\t{status}\n" for mode, path, status in rows)
        run = subprocess.run(runner + ["--test262-fuel", "100000", "--test262-realms", first, second],
                             text=True, input=inputs, stdout=subprocess.PIPE, check=True)
        if run.stdout != expected:
            raise AssertionError(f"Expected {expected!r}, observed {run.stdout!r}")
        print(f"{len(rows)} synchronous cross-realm Script outcomes verified")


if __name__ == "__main__":
    check(sys.argv[1:])
