"""Check that a normal Script cannot hide unresolved work or a rejected job."""
from pathlib import Path
import subprocess
import sys
import tempfile


def check(runner):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)

        def write(name, text):
            path = folder / name
            path.write_text(text, encoding="utf-8")
            return path

        setup = write("setup.js", "let n=0; function check(v){if(!v)throw 1;}")
        empty = write("empty.js", "0;")
        write("ok_FIXTURE.js", "n++; export const x=42;")
        write("bad_FIXTURE.js", "export const ;")
        write("data_FIXTURE.json", '{"x":42}')
        cases = [
            # Guard updates must see both a deletion and the absence of
            # changes to enumerability during repeated value writes.
            ('let x={a:1,b:2,c:3},seen="";for(const k in x){seen+=k;'
             'x.a=2;if(k==="a")delete x.b;}check(seen==="ac");', "normal"),
            ('let x={a:1,b:2},seen="";for(const k in x){seen+=k;'
             'for(let i=0;i<100;i++)x[k]=i}check(seen==="ab");', "normal"),
            ('let a=new ArrayBuffer(16),d=new DataView(a);a.transfer();let caught=false;'
             'try{d.getUint8(0)}catch(e){caught=e instanceof TypeError}check(caught);', "normal"),
            # A shared translation must respect the actual receiver, lexical
            # environment, current properties and effects of each invocation.
            ("function f(x){n++;return this.k+x+n;} let a={k:2,f}, b={k:3,f};"
             "check(a.f(1)===4);check(b.f(2)===7);f.tag=10;"
             "a.k=4;check(a.f(3)===10&&n===3);", "normal"),
            ("function make(x){return ()=>++x} let a=make(1),b=make(10);"
             "check(a()===2&&b()===11&&a()===3);", "normal"),
            ("function C(x){this.x=x;++n}let a=new C(1);C.prototype={k:3};"
             "let b=new C(2);check(!a.k&&a.x===1&&b.k===3&&b.x===2&&n===2);", "normal"),
            ("function* g(x){yield ++x;yield x+=2;return ++x}let a=g(0),b=g(2);"
             "check(a.next().value===1&&b.next().value===3&&a.next().value===3);"
             "check(a.next().value===4&&a.next().done&&b.next().value===5);", "normal"),
            ("function f(x){if(x)throw ++n;return ++n}check(f(0)===1);"
             "try{f(1)}catch(e){check(e===2)}check(f(0)===3);", "normal"),
            ("check(Math.random()*4503599627370496===2973313358764011);"
             "check(Math.random()*4503599627370496===2414551778052100);", "normal"),
            ("check(Math.random()*4503599627370496===2973313358764011);", "normal"),
            ("check(!Object.prototype.hasOwnProperty('__proto__'));", "normal"),
            ("check(typeof print==='undefined'&&typeof $DONE==='undefined');", "normal"),
            ("Promise.resolve().then(()=>{n++});", "normal"),
            ("check(n===0);", "normal"),
            ("Promise.resolve().then(()=>{throw 1});", "unhandled-rejection"),
            ("Promise.reject(1).catch(()=>{});", "normal"),
            ("Promise.reject(1);Promise.reject(2).catch(()=>{});", "unhandled-rejection"),
            ("import('./ok_FIXTURE.js').then(ns=>check(ns.x===42&&n===1));", "normal"),
            ("import('./ok_FIXTURE.js').then(ns=>check(ns.x===0));", "unhandled-rejection"),
            ("import('./bad_FIXTURE.js').catch(e=>check(e instanceof SyntaxError));", "normal"),
            ("import('./absent.js').catch(e=>check(e instanceof TypeError));", "normal"),
            ("import('./absent.js');", "unhandled-rejection"),
            ("import('');", "unhandled-rejection"),
            ("import('').catch(e=>check(e instanceof TypeError));", "normal"),
            ("import('').then(()=>{throw 1},e=>check(e instanceof RangeError));", "unhandled-rejection"),
            ("import('../unavailable.js');", "pending-import"),
            ("Promise.reject(1);import('../unavailable.js');", "pending-import"),
            ("const p=Promise.reject(1);Promise.resolve().then(()=>p.catch(()=>{}));", "normal"),
            ("import('./data_FIXTURE.json',{with:{type:'json'}}).then(ns=>check(ns.default.x===42));",
             "normal"),
            ("import('./data_FIXTURE.json',{with:{type:'json'}}).then(ns=>check(ns.default.x===0));",
             "unhandled-rejection"),
            ("throw 1;", "throw"),
            ("const x;", "syntax-error"),
        ]
        rows = [(write(f"case{i}.js", text), status) for i, (text, status) in enumerate(cases)]
        inputs = "".join(f"script\t{path}\n" for path, _ in rows)
        expected = [f"script\t{path}\t{status}" for path, status in rows]
        run = subprocess.run([*runner, "--test262-scheduled", setup, empty],
                             input=inputs, text=True, check=True, stdout=subprocess.PIPE)
        for want, got in zip(expected, run.stdout.splitlines(), strict=True):
            if want != got:
                raise AssertionError(f"Expected {want!r}, observed {got!r}")
        legacy = write("legacy.js", "const p={}; const o={}; o.__proto__=p;"
                       "check(o.__proto__===p&&Object.getPrototypeOf(o)===p);")
        browser = [legacy]
        # FunctionDeclarationInstantiation compares the formal names, and
        # treats the implicit arguments object separately from the formals.
        for i, params in enumerate(("", "x", "...xs", "x=1", "arguments")):
            expected = "before" if params == "arguments" else "block"
            browser.append(write(
                f"args{i}.js",
                f"(function({params}){{var before=arguments,block;"
                "{block=arguments;function arguments(){}}"
                "check(typeof block==='function'&&block!==before);"
                f"check(arguments==={expected});}}());"))
        # The browser compile operation requires the internal slot. The
        # receiver can inherit from a user-defined RegExp subclass.
        browser.append(write("compile.js",
                             "class S extends RegExp{} let re=new S('a','g');"
                             "check(re.compile('b')===re&&re.source==='b'&&!re.global);"))
        run = subprocess.run([*runner, "--test262-annex-b", "--test262-scheduled", setup, empty],
                             input="".join(f"script\t{p}\n" for p in browser), text=True,
                             check=True, stdout=subprocess.PIPE)
        if run.stdout != "".join(f"script\t{p}\tnormal\n" for p in browser):
            raise AssertionError(run.stdout)
        loop = write("loop.js", "let i=0;while(i<1152)i++;check(i===1152);")
        for limit, outcome in [(1000, "search-error"), (2000, "normal")]:
            run = subprocess.run([*runner, "--test262-annex-b", "--test262-fuel", str(limit),
                                  "--test262-scheduled", setup, empty],
                                 input=f"script\t{loop}\n", text=True, check=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            if run.stdout != f"script\t{loop}\t{outcome}\n":
                raise AssertionError((run.stdout, run.stderr))
            if limit == 1000 and "iteration search exhausted" not in run.stderr:
                raise AssertionError(run.stderr)
        print(f"{len(cases)+len(browser)+2} scheduled Script outcomes verified")

        schedules = [
            ("0;", "normal", 0),
            ("const x;", "syntax-error", 0),
            ("Promise.reject(5);", "unhandled-rejection", 0),
            ("Promise.reject(5).catch(()=>{});", "normal", 1),
            ("Promise.resolve().then(()=>{});throw 1;", "throw", 1),
            ("Promise.resolve().then(()=>{throw 1});", "unhandled-rejection", 1),
            ("Promise.resolve().then().then();", "normal", 2),
            ("async function f(){await 1; await 2} f();", "normal", 2),
            ("Promise.resolve().then(()=>Promise.resolve(2)).then(x=>{if(x!==2)throw x});",
             "normal", 4),
            ("Promise.resolve().then(()=>{Promise.resolve().then(()=>{throw 2});});",
             "unhandled-rejection", 2),
            ("let n=0;const step=()=>++n;Promise.resolve().then(step);Promise.resolve().then(step);"
             "Promise.resolve().then(()=>{if(n!==2)throw n;});", "normal", 3),
            ('Promise.resolve().then(()=>eval("Promise.resolve().then(()=>0);"));', "normal", 4),
            ("Promise.resolve().then(()=>{const m=new Int32Array(new SharedArrayBuffer(4));"
             "if(Atomics.add(m,0,7)!==0||Atomics.load(m,0)!==7)throw m;});", "normal", 1),
        ]
        run = subprocess.run([*runner, "--promise-script", *(src for src, _, _ in schedules)],
                             text=True, check=True, stdout=subprocess.PIPE)
        expected = [f"{label}\t{n}\t{4*(n+1)}" for _, label, n in schedules]
        if run.stdout.splitlines() != expected:
            raise AssertionError(run.stdout)
        print(f"{len(schedules)} Promise-only schedules verified")


if __name__ == "__main__":
    check(sys.argv[1:] or ["lean", "-s", "65536", "--run", "tools/RunRealm.lean"])
