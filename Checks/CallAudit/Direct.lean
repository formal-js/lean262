import Checks.CallAudit
import Ecma262.Runtime.CallAudit
import Ecma262.Runtime.ArgumentAudit.Evaluation

namespace Checks.CallAudit.Direct
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Checks.ClassSyntax (MatchNT lp rp)
open Checks.PatternAudit (thisT thisRhs rhs)
open Ecma262.Runtime.CallAudit

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def lhs {xs : Stream} (f : MatchNT .CallExpression xs) : MatchNT .LeftHandSideExpression xs := by
  intro ρ args rest out body next
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  exact f (rest := rest) .done

def methodCall : MatchNT .CallExpression [thisT,dot,c,lp,rp] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [thisT,dot,c,lp,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [thisT,dot,c,lp,rp] leaving rest
  exact thisDot (rest := lp :: rp :: rest) (emptyArgs (rest := rest) .done)

def chainCall : MatchNT .CallExpression [thisT,dot,c,lp,rp,lp,rp] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [thisT,dot,c,lp,rp,lp,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl next
  exact methodCall (rest := lp :: rp :: rest) (emptyArgs (rest := rest) .done)

variable (r : Realm)

theorem strict_tail :
    ∃ c, ScriptSyntax.translateBody r {strict := true} {} (root (concise (lhs methodCall))) =
      .ok (.body {code := .return c}) ∧ c.denote r = evaluate r true true (property r true) (.done []) := ⟨_,rfl,rfl⟩

theorem sloppy_no_tail :
    ∃ c, ScriptSyntax.translateBody r {} {} (root (concise (lhs methodCall))) =
      .ok (.body {code := .return c}) ∧ c.denote r = evaluate r false false (property r false) (.done []) := ⟨_,rfl,rfl⟩

theorem only_outer_tail :
    ∃ c, ScriptSyntax.translateBody r {strict := true} {} (root (concise (lhs chainCall))) =
      .ok (.body {code := .return c}) ∧ c.denote r = evaluate r true true (evaluate r true false (property r true) (.done []))
          (.done []) := ⟨_,rfl,rfl⟩

def dots : Token := {text := [46,46,46]}

def spread : MatchNT .Arguments [lp,dots,thisT,rp] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [lp,dots,thisT,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  refine .word rfl ?_
  refine Derivation.call (part := [dots,thisT]) (ts := rp :: rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.skip (.word rfl .done))
  exact .word rfl (thisRhs (rest := rp :: rest) .done)

def evalSpread : MatchNT .CallExpression [evalToken,lp,dots,thisT,rp] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [evalToken,lp,dots,thisT,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [evalToken,lp,dots,thisT,rp] leaving rest
  exact evalMember (rest := lp :: dots :: thisT :: rp :: rest) (spread (rest := rest) .done)

variable {δ : Dispatch} {h h₁ h₂ h₃ : Heap} {env : EnvId}

/-- eval(...this) can return undefined without ever invoking %eval%.
Retain the effects of obtaining and exhausting the iterator. -/
theorem parsed_empty_spread
    (resolve : Runs δ h evalRef h₁ (.ok (.ref ⟨.binding env (lit "eval"),false⟩)))
    (lookup : Runs δ h₁ (getValue r (.ref ⟨.binding env (lit "eval"),false⟩))
      h₂ (.ok (.object r.evalFunction)))
    {h₄ h₅ : Heap} {it : IteratorRecord} {v : Value}
    (thisValue : Runs δ h₂ (evalValue r (rhs.eval r)) h₄ (.ok v))
    (iterator : Runs δ h₄ (getSyncIterator r v) h₅ (.ok it))
    (done : Runs δ h₅ (it.takeValue r) h₃ (.ok none)) :
    ∃ p, Syntax.expression r false (expr (lhs evalSpread)) = .ok p ∧
      Runs δ h p h₃ (.ok (.value .undefined)) :=
  by
    refine ⟨evaluate r false false evalRef (argumentListEvaluation r [.spread (rhs.eval r)]),rfl,
      empty_spread resolve lookup ?_⟩
    rw [ArgumentAudit.arguments_iff]
    simp only [ArgumentAudit.arguments,ArgumentAudit.extend,← ReferenceRecords.run_eval,
      ← ArgumentAudit.run_sync]
    have stopped : ArgumentAudit.stepValue δ r it h₅ h₃ (.ok none) := by
      rw [← ArgumentAudit.run_take]
      exact done
    exact .inl ⟨_,[],.inl ⟨_,_,thisValue,.inl ⟨_,_,iterator,.done stopped⟩⟩,rfl,rfl⟩

/-- An iterator failure during a later argument must abort the call, even
when there is already a first argument available for PerformEval. -/
theorem later_spread_failure {first rest : Evaluation}
    {h₄ h₅ h₆ : Heap} {it : IteratorRecord} {v source : Value} {err : Abrupt}
    (resolve : Runs δ h evalRef h₁ (.ok (.ref ⟨.binding env (lit "eval"),false⟩)))
    (lookup : Runs δ h₁ (getValue r (.ref ⟨.binding env (lit "eval"),false⟩))
      h₂ (.ok (.object r.evalFunction)))
    (arg : Runs δ h₂ (evalValue r first) h₄ (.ok v))
    (src : Runs δ h₄ (evalValue r rest) h₅ (.ok source))
    (iterator : Runs δ h₅ (getSyncIterator r source) h₆ (.ok it))
    (failed : Runs δ h₆ (it.takeValue r) h₃ (.error err)) :
    Runs δ h (evaluate r false false evalRef
      (argumentListEvaluation r [.single first,.spread rest])) h₃ (.error err) := by
  apply evaluation_iff.mpr
  refine .inr ⟨_,_,resolve,.inr ⟨_,_,lookup,.error err,?_,rfl⟩⟩
  have test : direct r (.ref ⟨.binding env (lit "eval"),false⟩) (.object r.evalFunction) = true :=
    direct_iff.mpr ⟨⟨_,rfl,rfl,rfl⟩,rfl⟩
  rw [after,test,ite_eq_left rfl,ArgumentAudit.run_arguments]
  have stopped : ArgumentAudit.stepValue δ r it h₆ h₃ (.error err) := by
    rw [← ArgumentAudit.run_take]
    exact failed
  refine .inr ⟨_,?_,rfl⟩
  simp only [ArgumentAudit.arguments,ArgumentAudit.extend,← ReferenceRecords.run_eval,
    ← ArgumentAudit.run_sync]
  exact .inl ⟨_,[v],.inl ⟨_,_,arg,rfl,rfl⟩,
    .inr ⟨_,.inl ⟨_,_,src,.inl ⟨_,_,iterator,.error stopped⟩⟩,rfl⟩⟩

def newT : Token := {text := [110,101,119]}

def bareNew : MatchNT .LeftHandSideExpression [newT,thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [newT,thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [newT,thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .word rfl ?_
  prefixRule [thisT] leaving rest
  exact thisMember (rest := rest) .done

def explicitNew : MatchNT .LeftHandSideExpression [newT,thisT,lp,rp] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [newT,thisT,lp,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [newT,thisT,lp,rp] leaving rest
  refine Derivation.call (part := [newT,thisT,lp,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by simp) ?_ rfl .done
  exact .word rfl (thisMember (rest := lp :: rp :: rest) (emptyArgs (rest := rest) .done))

theorem new_equivalent :
    Syntax.expression r false (expr bareNew) =
      .ok (do return .value (← evaluateNew r (rhs.eval r) (.done []))) ∧
    Syntax.expression r false (expr explicitNew) = Syntax.expression r false (expr bareNew) :=
  ⟨rfl,rfl⟩

end Checks.CallAudit.Direct
