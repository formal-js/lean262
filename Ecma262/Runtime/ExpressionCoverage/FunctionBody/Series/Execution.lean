module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Assemble
public import Ecma262.Runtime.StatementAudit.Evaluation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
open Grammar ScriptSyntax LoopAudit
open StatementAudit (Through Stopped)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {x : Node} {ts us : Grammar.Stream} {ρ σ : Env}
    {path : List Nat} {tail : Bool} {δ : Dispatch} {h f : Heap} {res : Outcome Completion}
    {program : ScriptBody}

def Execution (ctx : Context) (x : Node) (path : List Nat) (tail : Bool) (δ : Dispatch)
    (h f : Heap) (res : Outcome Completion) :=
  ∃ runs, Order ctx x (0::0::path) tail runs ∧
    match res with
    | .ok (.normal v) => Through δ h none (runs.map (·.denote ctx.realm)) f v
    | _ => Stopped δ h (runs.map (·.denote ctx.realm)) none f res

private theorem run_list (r : Realm) (runs : List IR.Stmt) :
    Runs δ h ((ScriptBody.list (runs.map pack)).run r) f res ↔
      match res with
      | .ok (.normal v) => Through δ h none (runs.map (·.denote r)) f v
      | _ => Stopped δ h (runs.map (·.denote r)) none f res := by
  rw [show (ScriptBody.list (runs.map pack)).run r = sequence (runs.map (·.denote r)) by
    simp [ScriptBody.list,ScriptBody.run,IR.Stmt.denote,pack,List.map_map,Function.comp_def]]
  exact StatementAudit.sequence_iff

/-- For the actual compiled body, each finite execution evaluates
the whole statement list or stops at its first abrupt completion.
The source order and the syntax paths are shared in both directions. -/
theorem execution (p : Input ctx .FunctionBody (body ts ρ us σ x))
    (test : items x = true) (expr : Children ctx (body ts ρ us σ x))
    (code : compile ctx.realm ctx.opts (body ts ρ us σ x) path ctx.cfg tail = .ok (.body program)) :
    Runs δ h (program.run ctx.realm) f res ↔ Execution ctx x path tail δ h f res := by
  constructor
  · intro run
    obtain ⟨runs,order⟩ := ordered p test expr path tail
    rw [order.body_compiled] at code
    cases code
    exact ⟨runs,order,(run_list ctx.realm _).mp run⟩
  · rintro ⟨runs,order,run⟩
    rw [order.body_compiled] at code
    cases code
    exact (run_list ctx.realm _).mpr run

end Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series
