import Ecma262.Semantics

/-!
Generate kernel checks of the data lowering of function bodies.

    lake env lean --run tools/IRCheck.lean NAMESPACE [--strict] [--module] FILE.js...

parses each file as a Script with the verified chart parser (as strict code
with `--strict`), lowers every function declaration, and every function,
method, class field initializer and static block nested in it, with
`compileFunctionData` (natively, in a fixed realm, under each strictness and
each choice of the browser flag, the source's Annex B flag and the
translation options), and prints the Lean module of `IR.Export.emit`. For
each such code it states

    compileFunctionData r (fnSlots slots strict annexB) opts = .ok (ir strict slots.site.path)

for every strictness, realm `r`, options `opts`, Annex B flag and slots
`slots`, where `fnSlots` stores the code's parameter and body nodes and the
strictness in `slots` (and the field name of a field initializer), and the
module goal of `--module`. The IR mentions `strict` where it depends on the
strictness; where it depends on the choices otherwise the right side is
`outcome strict r.browser annexB ...`. The kernel checks `Eq.refl` once with
the choices symbolic, or for each choice the lowering reads before it
decides the IR. The IR mentions the function's site path symbolically.
`tools/body_ir.sh` regenerates `Checks/BodyIR` with this tool.
-/

open Ecma262.Runtime

def main (args : List String) : IO UInt32 := do
  let ns :: rest := args | IO.eprintln "usage: IRCheck NAMESPACE [--strict] [--module] FILE..."; return 2
  let o : IR.Export.Options := {strict := rest.contains "--strict", moduleGoal := rest.contains "--module"}
  let paths := rest.filter (!·.startsWith "--")
  let files ← paths.mapM fun (p : String) => do
    let label := ((p.splitOn "/").getLast!.splitOn ".").head!
    return (label,← IO.FS.readFile p)
  match IR.Export.emit IR.Export.realm ns o files with
  | .ok text => IO.print text; return 0
  | .error e => IO.eprintln e; return 1
