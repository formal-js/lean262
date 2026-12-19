import Checks.BodyIR.VcScaling
import Checks.BodyIR.Showcase
import Checks.BodyIR.ShowcaseStrict
import Lean

/-!
Kernel timings of the data lowering.

    lake env lean tools/IRBench.lean

`#kernel_time n ns` re-checks, `n` times each, the proof of every `lowered_at` theorem
under the namespace `ns` of `Checks.BodyIR`, and reports the fastest and the median kernel
time. Only the kernel runs: the proof terms are the ones the elaborator stored. The
micro-benchmarks at the end time the kernel evaluation of the per-node passes of the
lowering on the body of f16 (2,007 parse nodes), the lowering with strictness symbolic.
-/

open Lean Elab Command

namespace IRBench

def kernelTime (decl : Declaration) : CommandElabM Nat := do
  let env ← getEnv
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 100000 decl none with
  | .ok _ => pure ()
  | .error e => throwError "kernel rejected {decl.getTopLevelNames}: {e.toMessageData {}}"
  let t1 ← IO.monoNanosNow
  return t1 - t0

def ms (ns : Nat) : String :=
  let tenths := (ns + 50000) / 100000
  s!"{tenths / 10}.{tenths % 10} ms"

/-- Re-check a theorem `n` times; the fastest and the median time. -/
def timeTheorem (n : Nat) (name : Name) : CommandElabM (Nat × Nat) := do
  let .thmInfo info ← getConstInfo name | throwError "{name} is not a theorem"
  let decl := Declaration.thmDecl {info with name := name ++ `bench}
  let mut times := #[]
  for _ in [0:n] do
    times := times.push (← kernelTime decl)
  let sorted := times.qsort (· < ·)
  return (sorted[0]!,sorted[sorted.size / 2]!)

elab "#kernel_time " n:num ns:ident : command => do
  let pre := `Checks.BodyIR ++ ns.getId
  let names := (← getEnv).constants.fold (init := #[]) fun acc name _ =>
    if pre.isPrefixOf name && name.getString! == "lowered_at" then acc.push name else acc
  let names := names.qsort (·.toString < ·.toString)
  let mut total := 0
  for name in names do
    let (best,median) ← timeTheorem n.getNat name
    total := total + best
    logInfo m!"{name.getPrefix.replacePrefix pre .anonymous}: {ms best} (median {ms median})"
  logInfo m!"{ns.getId}: {names.size} functions, {ms total} in total"

elab "#kernel_time_thm " n:num ids:ident* : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverload id
    let (best,median) ← timeTheorem n.getNat name
    logInfo m!"{name}: {ms best} (median {ms median})"

end IRBench

#kernel_time 5 VcScaling
#kernel_time 5 Showcase
#kernel_time 5 ShowcaseStrict

/-! The passes of the lowering on the body of f16, for every strictness, realm and option. -/

namespace IRBench.Micro
open Ecma262 Ecma262.Grammar Ecma262.Runtime ScriptSyntax
open Checks.BodyIR.VcScaling.f16.f16 (bodyNode psNode ir)

def allNodes (p : Node → Bool) (tree : Node) : Bool :=
  tree.fold fun node below => p node && below.all id

/-- A bare traversal. -/
theorem traversal : allNodes (fun _ => true) bodyNode = true := by kernel_rfl
/-- `translateBody`'s test for pending supplemental parses. -/
theorem covers : runtimeCoversReady bodyNode = true := by kernel_rfl
/-- `withLegacySites`'s test for function declarations. -/
theorem declarations : bodyNode.containsRec .FunctionDeclaration = false := by kernel_rfl
/-- The local early errors that `compileNode` checks. -/
theorem expressions :
    allNodes (fun n => !exprGuard n || validExpressionNode false false false n) bodyNode = true := by
  kernel_rfl
theorem statements :
    allNodes (fun n => !stmtGuard n || (validStatementNode {} false false n).isOk) bodyNode = true := by
  kernel_rfl
/-- The fold of `compileNode` over the body and the parameters. -/
theorem body (r : Realm) (strict browser annexB calls catchVar : Bool) (path : List Nat) :
    bodyNode.fold (compileNode {r with browser} ⟨calls,catchVar⟩) (1::path)
      {strict, annexB := browser || annexB} false = .ok (.body (ir strict path).body) := by
  kernel_rfl
theorem params (r : Realm) (strict browser annexB calls catchVar : Bool) (path : List Nat) :
    psNode.fold (compileNode {r with browser} ⟨calls,catchVar⟩) (0::path)
      {strict, annexB := browser || annexB} false = .ok (.params (ir strict path).params) := by
  kernel_rfl

end IRBench.Micro

#kernel_time_thm 5 IRBench.Micro.traversal IRBench.Micro.covers IRBench.Micro.declarations
  IRBench.Micro.expressions IRBench.Micro.statements IRBench.Micro.body IRBench.Micro.params
