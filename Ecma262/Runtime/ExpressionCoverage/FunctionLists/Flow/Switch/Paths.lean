module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Statements

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT}

/-- A clause checks its own breaks. It passes other
statements to the nested switch induction with the original iteration flag.
Do not descend into the expressions or their nested function bodies. -/
def forward : NT → List Node → Bool
  | .Statement,[.production .BreakStatement _ _ [.terminal _,.terminal _]]
  | .SwitchStatement,_ | .CaseBlock,_ | .CaseClauses,_ | .CaseClause,_
  | .DefaultClause,_ | .StatementList,_ | .StatementListItem,_ | .IfStatement,_ => true
  | _,_ => false

def targets : Node → List Node
  | x@(.production k _ _ ys) =>
    if forward k ys then ys.attach.flatMap (fun y => targets y.val)
    else if k = .Statement ∧ isLabelledFunction x = false then [x] else []
  | _ => []
termination_by x => sizeOf x
decreasing_by
  have h := List.sizeOf_lt_of_mem y.property
  simp
  omega

def branches : Node → List Node
  | .production .Statement _ _ [.production .BreakableStatement _ _ [sw]] => targets sw
  | _ => []

theorem lift (go : forward k ys = true) (mem : y ∈ ys) (found : z ∈ targets y) :
    z ∈ targets (.production k ts ρ ys) := by
  rw [targets.eq_def]
  simp only [go,ite_true]
  exact List.mem_flatMap.mpr ⟨⟨y,mem⟩,List.mem_attach ..,found⟩

private theorem member {x y : Node} (h : y ∈ targets x) :
    Within x y ∧ ∃ ts ρ ys, y = .production .Statement ts ρ ys := by
  rw [targets.eq_def] at h
  split at h
  · rename_i k ts ρ ys
    split at h
    · obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp h
      obtain ⟨inside,form⟩ := member mem
      exact ⟨(child p.property).position.trans inside,form⟩
    split at h
    · rename_i kind
      obtain ⟨rfl,_⟩ := kind
      cases List.mem_singleton.mp h
      exact ⟨.self _,_,_,_,rfl⟩
    · contradiction
  · contradiction
termination_by sizeOf x
decreasing_by
  subst_vars
  have small := List.sizeOf_lt_of_mem p.property
  simp
  omega

theorem production (mem : y ∈ branches x) : ∃ ts ρ ys, y = .production .Statement ts ρ ys := by
  unfold branches at mem
  split at mem
  · exact (member mem).2
  · contradiction

theorem tag (mem : y ∈ branches x) : y.symbol = some .Statement := by
  obtain ⟨_,_,_,rfl⟩ := production mem
  rfl

theorem below (mem : y ∈ branches x) : Below x y := by
  unfold branches at mem
  split at mem
  · obtain ⟨pos,_⟩ := member mem
    exact ⟨Within.trans ⟨[0,0],rfl⟩ pos,by have h := pos.le; simp; omega⟩
  · contradiction

def Supply (P : Node → Prop) (x : Node) := ∀ y ∈ targets x, P y

theorem Supply.down {P : Node → Prop} (s : Supply P (.production k ts ρ ys))
    (go : forward k ys = true) (mem : y ∈ ys) : Supply P y :=
  fun _ found => s _ (lift go mem found)

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
