module

public import Ecma262.Runtime.SimpleAudit.Return

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SimpleAudit.Flags
open Grammar

/-- Statement-bearing paths between the current FunctionBody and a
return. They stop at declarations, expression subtrees, nested functions
and class static blocks. -/
def parents : List NT :=
  [.FunctionBody,.FunctionStatementList,.StatementList,.StatementListItem,.Statement,
   .BlockStatement,.Block,.IfStatement,.BreakableStatement,.IterationStatement,
   .WhileStatement,.DoWhileStatement,.ForStatement,.ForInOfStatement,.WithStatement,
   .LabelledStatement,.LabelledItem,.SwitchStatement,.CaseBlock,.CaseClauses,.CaseClause,
   .DefaultClause,.TryStatement,.Catch,.Finally]

inductive LocalReturn : Node → Env → Prop
  | here : LocalReturn (.production .ReturnStatement ts ρ xs) ρ
  | descend (parent : nt ∈ parents) (child : node ∈ xs) (inner : LocalReturn node result) :
      LocalReturn (.production nt ts ρ xs) result

private def forwarded : List Argument → Bool
  | .pass .Yield :: .pass .Await :: _ => true
  | _ => false

private def passes : Atom → Bool
  | .opt a => passes a
  | .call nt args => if (NT.ReturnStatement :: parents).contains nt then forwarded args else true
  | _ => true

private def checked (cfg : Config) : Bool :=
  parents.all fun nt => (productions cfg nt).all fun r => r.rhs.all passes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Both Annex B extensions which supply statement children are
checked against the generated rules too. -/
private theorem checked_cfg (cfg : Config) : checked cfg = true := by
  rcases cfg with ⟨(_|_),moduleGoal,(_|_),u,n,count⟩ <;> rfl

private theorem passed {cfg : Config} {ρ : Env}
    (tag : nt ∈ NT.ReturnStatement :: parents) (ok : passes (.call nt args) = true) :
    asyncMode (bindArgs cfg ρ args) = asyncMode ρ := by
  simp only [passes,List.contains_iff_mem,tag,ite_true] at ok
  unfold forwarded at ok
  split at ok
  · rfl
  · contradiction

variable {cfg : Config} {ρ target : Env} {node : Node}

private theorem head_tail (ok : (a :: body).all passes = true) :
    passes a = true ∧ body.all passes = true := by simpa only [List.all_cons,Bool.and_eq_true] using ok

private theorem forest (d : Derivation cfg (productions cfg) ρ body ts rest)
    (ok : body.all passes = true) (member : node ∈ d.forest) (route : LocalReturn node target) :
    asyncMode target = asyncMode ρ := by
  induction d generalizing node with
  | done => cases member
  | skip _ ih | noLT _ _ ih | look _ _ ih =>
    exact ih (head_tail ok).2 member route
  | take _ ih =>
    simp only [List.all_cons,passes] at ok
    exact ih ok member route
  | chars _ _ ih | word _ _ ih | char _ _ ih | token _ _ _ ih =>
    rcases List.mem_cons.mp member with rfl|m
    · cases route
    · exact ih (head_tail ok).2 m route
  | call rule _ _ _ _ inside after =>
    obtain ⟨first,tail⟩ := head_tail ok
    rcases List.mem_cons.mp member with rfl|m
    · cases route with
      | here => exact passed (.head _) first
      | descend parent child inner =>
        have good := List.all_eq_true.mp (List.all_eq_true.mp (checked_cfg cfg) _ parent) _ rule
        exact (inside good child inner).trans (passed (.tail _ parent) first)
    · exact after tail m route

theorem in_body (d : Parse cfg .FunctionBody args ts) (route : LocalReturn (root d) target) :
    asyncMode target = asyncMode (bindArgs cfg (fun _ => false) args) := by
  cases d with
  | call rule _ sub _ done =>
    cases done
    cases route with
    | descend parent child inner =>
      have good := List.all_eq_true.mp (List.all_eq_true.mp (checked_cfg cfg) _ parent) _ rule
      exact forest sub good child inner

def wrapper (asynchronous generator : Bool) : NT :=
  if generator then if asynchronous then .AsyncGeneratorBody else .GeneratorBody
  else .AsyncFunctionBody

/-- A wrapper delegates to FunctionBody with fixed grammar arguments,
irrespective of any inherited flags at its own definition site. -/
theorem wrapped (asynchronous generator : Bool) (valid : asynchronous || generator)
    (d : Parse cfg (wrapper asynchronous generator) args ts)
    (present : node ∈ (root d).children) (route : LocalReturn node target) :
    asyncMode target = (asynchronous && generator) := by
  cases d with
  | call rule _ sub _ done =>
    cases done
    change node ∈ sub.forest at present
    generalize _ ++ [] = stream at sub
    cases asynchronous <;> cases generator
    · contradiction
    all_goals
      simp only [wrapper,ite_true,Bool.false_eq_true,ite_false,productions,
        rulesGeneratorBody,rulesAsyncGeneratorBody,rulesAsyncFunctionBody,List.mem_singleton] at rule
      cases rule
      cases sub with
      | call nested _ body _ last =>
        cases last
        cases List.mem_singleton.mp present
        cases route with
        | descend parent child inner =>
          have good := List.all_eq_true.mp (List.all_eq_true.mp (checked_cfg cfg) _ parent) _ nested
          exact forest body good child inner

end Ecma262.Runtime.SimpleAudit.Flags
