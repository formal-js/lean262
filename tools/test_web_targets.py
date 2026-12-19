"""Check Annex B call targets, error timing and strict early errors."""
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

        setup = write("setup.js", """let calls=0,rhs=0,closed=0,steps=0;
function check(b){if(!b)throw 0;}
function target(){calls++;return 1;}
function abrupt(){calls++;throw 42;}
function iterator(){return {
    [Symbol.iterator](){return this;},
    next(){steps++;return {value:1,done:steps>1};},
    return(){closed++;return {};}
};}""")
        empty = write("empty.js", "0;")
        ordinary = ["=", "*=", "/=", "%=", "+=", "-=", "<<=", ">>=", ">>>=",
                    "&=", "^=", "|=", "**="]
        forms = [f"target() {op} ++rhs" for op in ordinary]
        forms.extend(["target()++", "target()--", "++target()", "--target()",
                      "((target())) = ++rhs", "for (target() in {a:1}) {rhs++;}",
                      "for (target() of iterator()) {rhs++;}"])
        syntax = [(write(f"write{i}.js", form + ";"), "accepted") for i, form in enumerate(forms)]
        for i, op in enumerate(["&&=", "||=", "??="]):
            syntax.append((write(f"logical{i}.js", f"target() {op} 1;"), "rejected"))
        for web in [False, True]:
            args = [*runner, *(["--test262-annex-b"] if web else []), "--syntax-files"]
            cases = [(mode, path, expected if web and mode == "script" else "rejected")
                     for path, expected in syntax for mode in ("script", "strict", "module")]
            verify(args, cases)

        cases = []
        for i, form in enumerate(forms):
            for fail in (False, True):
                expr = form.replace("target()", "abrupt()") if fail else form
                loop = form.startswith("for ")
                reason = "e===42" if fail and not loop else "e instanceof ReferenceError"
                count = int(" of " in form)
                source = (f"let caught=false;try{{{expr};}}catch(e){{caught=({reason});}}"
                          f"check(caught&&calls===1&&rhs===0&&closed===0&&steps==={count});")
                cases.append(("script", write(f"eval{i}_{int(fail)}.js", source), "normal"))
        cases.append(("script", write("empty-loop.js",
                      "for (abrupt() of []) {rhs++;} check(calls===0&&rhs===0);"), "normal"))
        verify([*runner, "--test262-annex-b", "--test262-scheduled", setup, empty], cases)
        print(f"{len(syntax)*6} call-target syntax modes and {len(cases)} runtime outcomes verified")


def verify(args, cases):
    run = subprocess.run(args, input="".join(f"{mode}\t{path}\n" for mode, path, _ in cases),
                         text=True, check=True, stdout=subprocess.PIPE)
    expected = ["\t".join((mode, str(path), result)) for mode, path, result in cases]
    mismatches = [(want, got) for want, got in zip(expected, run.stdout.splitlines(), strict=True)
                  if want != got]
    if mismatches:
        raise AssertionError(mismatches)


if __name__ == "__main__":
    check(sys.argv[1:] or ["lean", "-s", "65536", "--run", "tools/RunRealm.lean"])
