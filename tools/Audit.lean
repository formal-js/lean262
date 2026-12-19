import Lean
import Ecma262
import Checks
open Lean
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless Name.isPrefixOf `Ecma262 mod || Name.isPrefixOf `Checks mod do continue
    count := count + 1
    for a in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "{name} depends on {a}"
  if count == 0 then throwError "No declarations inspected"
  logInfo m!"Checked axiom dependencies of {count} declarations, including generated auxiliaries."

run_cmd do
  let env ← getEnv
  let rows := (← IO.FS.readFile "clauses.tsv").splitOn "\n"
  for row in rows.drop 1 do
    let some decl := (row.splitOn "\t")[8]? | continue
    if !decl.isEmpty && !env.contains decl.toName then
      throwError "Unknown declaration in clauses.tsv: {decl}"
