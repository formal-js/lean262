"""Check multi-Script execution with small local inputs, independently of Test262."""
from pathlib import Path
import subprocess
import sys
import tempfile


def check(runner):
    with tempfile.TemporaryDirectory() as tmp:
        def script(name, code):
            path = Path(tmp) / (name + ".js")
            path.write_text(code, encoding="utf-8")
            return str(path)

        first = script("first", "let count = 40;")
        second = script("second", "count += 2;")
        fresh = script("fresh", "if (count !== 42) throw count; count++;")
        strict = script("strict", "if ((function(){ return this; })() !== undefined) throw 0;")
        early = script("early", "let x; let x;")
        late = script("late", "let undefined;")
        bad = script("bad", "null.x;")
        pending = script("pending", "Promise.resolve().then(function () { throw 1; });")
        getter = script("getter", "throw {get constructor(){throw new TypeError()}};")
        collections = script("collections", """
            let m = new Map([[-0, 1], [NaN, 2], [3, 4]]);
            let keys = m.keys();
            if (!Object.is(keys.next().value, 0) || m.get(0) !== 1) throw 1;
            if (!m.delete(NaN) || m.has(NaN)) throw 2;
            m.set(NaN, 5);
            if (keys.next().value !== 3 || m.get(NaN) !== 5) throw 3;
            m.clear();
            m.set(7, 8);
            if (keys.next().value !== 7 || !keys.next().done) throw 4;
            m.set(9, 10);
            if (!keys.next().done || m.size !== 2) throw 5;
            let log = [];
            let s = new Set([1, 2, 3]);
            s.forEach(x => {
                log.push(x);
                if (x === 1) { s.delete(2); s.add(4); }
                if (x === 3) { s.clear(); s.add(5); }
            });
            if (log.join() !== "1,3,5" || s.size !== 1) throw 6;
        """)
        computed = script("computed", """
            let o = {};
            for (const m of [new Map(), new WeakMap()]) {
                let second = {};
                let v = m.getOrInsertComputed(o, k => {
                    if (k !== o) throw 1;
                    m.set(k, 12);
                    m.set(second, 13);
                    return 14;
                });
                if (v !== 14 || m.get(o) !== 14 || m.get(second) !== 13) throw 2;
                if (m.getOrInsertComputed(o, () => { throw 3; }) !== 14) throw 4;
                if (!m.delete(o) || m.has(o) || m.getOrInsert(o, 15) !== 15) throw 5;
            }
            let sym = Symbol();
            let w = new WeakSet([o, sym]);
            if (!w.delete(sym) || w.has(sym) || !w.has(o)) throw 6;
        """)
        grouping = script("grouping", """
            const Original = Map;
            const object = {};
            const keys = [-0, NaN, object, 0, object, NaN];
            let i = 0;
            const result = Original.groupBy(["a", "b", "c", "d", "e", "f"], (item, j) => {
                if (j !== i++) throw 1;
                Map = function() { throw 2; };
                return keys[j];
            });
            if (Object.getPrototypeOf(result) !== Original.prototype || result.size !== 3) throw 3;
            const [x,y,z] = [...result.keys()];
            if (!Object.is(x, 0) || !Number.isNaN(y) || z !== object) throw 4;
            if (result.get(0).join() !== "a,d" || result.get(NaN).join() !== "b,f") throw 5;
            if (result.get(object).join() !== "c,e" || result.get(0) === result.get(object)) throw 6;
            let closed = 0;
            const source = {
                [Symbol.iterator]() { return this; },
                next() { return {value: 1, done: false}; },
                return() { closed++; throw 7; }
            };
            try { Original.groupBy(source, () => { throw object; }); throw 8; }
            catch (e) { if (e !== object || closed !== 1) throw 9; }
        """)
        combinations = script("combinations", """
            let set;
            const other = {
                size: 1,
                has() { throw 1; },
                keys() {
                    set.add(3);
                    return [2, 2, 4].values();
                }
            };
            set = new Set([1, 2]);
            if ([...set.difference(other)].join() !== "1") throw 2;
            set = new Set([1, 2]);
            if ([...set.union(other)].join() !== "1,2,3,4") throw 3;
            set = new Set([1, 2]);
            if ([...set.symmetricDifference(other)].join() !== "1,3,4") throw 4;
            set = new Set([1, 2]);
            let seen = [];
            const live = {
                size: Infinity,
                keys() { throw 5; },
                has(k) {
                    seen.push(k);
                    if (k === 1) { set.delete(2); set.add(3); set.add(2); }
                    return true;
                }
            };
            if ([...set.intersection(live)].join() !== "1,3,2") throw 6;
            if (seen.join() !== "1,3,2" || !set.isSubsetOf(live)) throw 7;
            let closed = 0;
            const closing = {
                size: 1,
                has() { throw 8; },
                *keys() {
                    try { yield 3; yield 4; }
                    finally { closed++; }
                }
            };
            if (set.isDisjointFrom(closing) || closed !== 1) throw 9;
            if (set.isSupersetOf(closing) || closed !== 2) throw 10;
        """)
        rows = [
            ("strict", grouping, "normal"), ("strict", combinations, "normal"),
            ("strict", collections, "normal"), ("strict", computed, "normal"),
            ("script", fresh, "normal"), ("script", fresh, "normal"),
            ("script", strict, "throw"), ("strict", strict, "normal"),
            ("script", early, "syntax-error"), ("script/SyntaxError", early, "mismatch"),
            ("script/SyntaxError", late, "matched"), ("script", bad, "throw"),
            ("script/TypeError", bad, "matched"), ("script/ReferenceError", bad, "mismatch"),
            ("script/TypeError", getter, "unexpected"), ("script", pending, "pending"),
        ]
        inputs = "".join(f"{mode}\t{path}\n" for mode, path, _ in rows)
        expected = "".join(f"{mode}\t{path}\t{status}\n" for mode, path, status in rows)
        run = subprocess.run(runner + [first, second], text=True, input=inputs,
                             stdout=subprocess.PIPE, check=True)
        if run.stdout != expected:
            raise AssertionError(f"Expected {expected!r}, observed {run.stdout!r}")
        for invalid in [bad, early]:
            run = subprocess.run(runner + [first, invalid], text=True, input="ready\t-\n",
                                 capture_output=True)
            if not run.returncode or run.stdout or "Harness did not complete normally" not in run.stderr:
                raise AssertionError(f"Unexpected setup result {run}")
        print(f"{len(rows)} Script outcomes and two setup failures verified")


if __name__ == "__main__":
    args = sys.argv[1:] or ["lean", "-s", "65536", "--run", "tools/RunRealm.lean"]
    check(args + ["--test262-files"])
