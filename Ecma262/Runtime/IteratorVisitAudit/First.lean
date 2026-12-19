module

public import Ecma262.Runtime.IteratorVisitAudit.Positions

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit
open ReferenceRecords
open ArgumentAudit (stepValue)
open IteratorFn (Visit)
open DestructuringAudit (cleanup)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Search for the first falsey callback answer for every, or the
first truthy answer for some and find. The raw value remains in the
log, so truthiness includes the realm's HTMLDDA rules. -/
def selects (r : Realm) (mode : Visit) (entry : Value × Value) : Bool :=
  match mode with
  | .every => !entry.2.toBoolean r.options.web
  | .some | .find => entry.2.toBoolean r.options.web
  | .forEach => false

def outcome (mode : Visit) (selected : Option (Value × Value)) : Value :=
  match mode with
  | .every => .boolean selected.isNone
  | .some => .boolean selected.isSome
  | .find => (selected.map Prod.fst).getD .undefined
  | .forEach => .undefined

/-- The log includes the final successful predicate call in the
short-circuit case. That call is followed by IteratorClose, with
no further IteratorStepValue. -/
inductive Completed (δ : Dispatch) (r : Realm) (mode : Visit)
    (it : IteratorRecord) (cb : Value) (h f : Heap) : Log → Prop
  | done (earlier : (visitPlan r mode).Prefix δ r it cb () 0 h mid log ())
      (done : stepValue δ r it mid f (.ok none)) :
      Completed δ r mode it cb h f log
  | stop (earlier : (visitPlan r mode).Prefix δ r it cb () 0 h mid log ())
      (take : stepValue δ r it mid got (.ok (some v)))
      (act : dispatchCall δ cb .undefined [v,.number (counter log.length)] got after (.ok ans))
      (test : selects r mode (v,ans) = true)
      (closed : cleanup δ it after f (.ok none) ∨
        ∃ obj, cleanup δ it after f (.ok (some (.object obj)))) :
      Completed δ r mode it cb h f (log ++ [(v,ans)])

variable {δ : Dispatch} {r : Realm} {mode : Visit} {it : IteratorRecord} {recv cb : Value}
    {h f mid : Heap} {n j : Nat} {log : Log} {v ans value : Value}

theorem decision :
    (visitPlan r mode).decide () v ans =
      if selects r mode (v,ans) then .inr (outcome mode (some (v,ans))) else .inl () := by
  cases mode <;> cases eq : ans.toBoolean r.options.web <;> simp [visitPlan,selects,outcome,eq]

theorem skipped (earlier : (visitPlan r mode).Prefix δ r it cb () n h mid log ()) :
    log.find? (selects r mode) = none := by
  apply List.find?_eq_none.mpr
  rintro ⟨v,ans⟩ mem yes
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,_,_,_,_,_,_,go,_⟩ := earlier.split_at atJ
  change (visitPlan _ _).decide () _ _ = .inl () at go
  rw [decision,ite_eq_left yes] at go
  contradiction

theorem first (earlier : (visitPlan r mode).Prefix δ r it cb () n h mid log ())
    (yes : selects r mode (v,ans) = true) :
    (log ++ [(v,ans)]).find? (selects r mode) = some (v,ans) := by
  rw [List.find?_append,skipped earlier,List.find?_cons,yes]
  rfl

/-- The successful answer can be computed directly from the first
qualifying entry in the chronological log. In particular find returns
the yielded value even for non-Boolean answers to the callback. -/
theorem first_match :
    visit δ r mode recv cb h f (.ok value) ↔
      ∃ ready iterated log, start δ r recv cb h ready (.ok iterated) ∧
        Completed δ r mode iterated cb ready f log ∧
        value = outcome mode (log.find? (selects r mode)) := by
  rw [visit_ok]
  constructor
  · rintro ⟨_,_,_,_,before,earlier,⟨done,rfl⟩|⟨_,_,v,ans,take,act,eq,closed⟩⟩
    · refine ⟨_,_,_,before,.done earlier done,?_⟩
      rw [skipped earlier]
      cases mode <;> rfl
    · rw [decision] at eq
      split at eq
      · rename_i yes
        cases eq
        refine ⟨_,_,_,before,.stop earlier take act yes closed,?_⟩
        rw [first earlier yes]
      · contradiction
  · rintro ⟨_,_,_,before,completed,rfl⟩
    cases completed with
    | done earlier done =>
      rw [skipped earlier]
      exact ⟨_,_,_,_,before,earlier,.inl ⟨done,by cases mode <;> rfl⟩⟩
    | stop earlier take act test closed =>
      rw [first earlier test]
      exact ⟨_,_,_,_,before,earlier,.inr ⟨_,_,_,_,take,act,by rw [decision,ite_eq_left test],closed⟩⟩

/-- Every observed pair including the final short-circuit answer
receives precisely the binary64 representation of its log position.
The heap at the start of the call is the one returned by the step. -/
theorem Completed.position (ran : Completed δ r mode it cb h f log)
    (atJ : log[j]? = some (v,ans)) :
    ∃ beforeStep got after,
      (visitPlan r mode).Prefix δ r it cb () 0 h beforeStep (log.take j) () ∧
      stepValue δ r it beforeStep got (.ok (some v)) ∧
      dispatchCall δ cb .undefined [v,.number (counter j)] got after (.ok ans) := by
  have pre {m : Heap} {earlier : Log}
      (history : (visitPlan r mode).Prefix δ r it cb () 0 h m earlier ())
      (atIndex : earlier[j]? = some (v,ans)) :
      ∃ beforeStep got after,
        (visitPlan r mode).Prefix δ r it cb () 0 h beforeStep (earlier.take j) () ∧
        stepValue δ r it beforeStep got (.ok (some v)) ∧
        dispatchCall δ cb .undefined [v,.number (counter j)] got after (.ok ans) := by
    obtain ⟨_,_,_,_,_,early,take,act,_⟩ := history.split_at atIndex
    rw [Nat.zero_add] at act
    exact ⟨_,_,_,early,take,act⟩
  cases ran with
  | done earlier _ => exact pre earlier atJ
  | @stop _ earlier _ _ _ _ history take act _ _ =>
    by_cases small : j < earlier.length
    · rw [List.getElem?_append_left small] at atJ
      rw [List.take_append_of_le_length (Nat.le_of_lt small)]
      exact pre history atJ
    · have large : earlier.length ≤ j := Nat.le_of_not_gt small
      rw [List.getElem?_append_right large] at atJ
      have eq : j = earlier.length := by
        have bound := List.getElem?_eq_some_iff.mp atJ
        obtain ⟨bound,_⟩ := bound
        simp only [List.length_singleton] at bound
        omega
      subst j
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at atJ
      obtain ⟨rfl,rfl⟩ := atJ
      rw [List.take_left]
      exact ⟨_,_,_,history,take,act⟩

/-- Any qualifying entry is both the first qualifying entry and the
very last call. This includes repeated occurrences of the same input. -/
theorem Completed.terminal (ran : Completed δ r mode it cb h f log)
    (atJ : log[j]? = some (v,ans)) (yes : selects r mode (v,ans) = true) :
    j+1 = log.length ∧ log.find? (selects r mode) = some (v,ans) ∧
      log.getLast? = some (v,ans) := by
  cases ran with
  | done earlier _ =>
    exact False.elim (List.find?_eq_none.mp (skipped earlier) _
      (List.mem_iff_getElem?.mpr ⟨j,atJ⟩) yes)
  | @stop _ earlier _ _ _ _ history take act test closed =>
    have large : earlier.length ≤ j := by
      apply Nat.le_of_not_lt
      intro lt
      rw [List.getElem?_append_left lt] at atJ
      exact List.find?_eq_none.mp (skipped history) _ (List.mem_iff_getElem?.mpr ⟨j,atJ⟩) yes
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atJ
    simp only [List.length_append,List.length_singleton] at bound
    have eq : j = earlier.length := by omega
    subst j
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero] at atJ
    rw [List.length_append,List.length_singleton,first history test,List.getLast?_concat]
    exact ⟨rfl,atJ,atJ⟩

/-- Transferring a heap invariant through normal termination requires
the final iterator step in the exhaustion case and the return lookup
and call in the short-circuit case. -/
theorem Completed.invariant (ran : Completed δ r mode it cb h f log)
    (P : Heap → Prop) (init : P h)
    (step : ∀ {x y result}, P x → stepValue δ r it x y (.ok result) → P y)
    (call : ∀ {x y v i answer}, P x →
      dispatchCall δ cb .undefined [v,.number (counter i)] x y (.ok answer) → P y)
    (close : ∀ {x y result}, P x → cleanup δ it x y (.ok result) → P y) :
    P f := by
  cases ran with
  | done earlier done =>
    exact step (earlier.invariant P init (fun ok got => step ok got)
      (fun ok act => call ok act)) done
  | stop earlier take act _ closed =>
    have before := earlier.invariant P init (fun ok got => step ok got)
      (fun ok act => call ok act)
    have after := call (step before take) act
    rcases closed with missing|⟨_,returned⟩
    · exact close after missing
    · exact close after returned

open IteratorConstructors (Installed Linked)
open IteratorTransformAudit (publicCall)
open WeakConstructors (enter)
variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {fn : ObjectId} {args : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem public_first (live : Installed r h) (link : Linked r h (Op.visit mode).member fn) :
    Runs dispatch h (publicCall r (Op.visit mode).member recv args) f (.ok value) ↔
      ∃ ready it log last,
        start dispatch r recv (argument args 0) (enter h r fn) ready (.ok it) ∧
        Completed dispatch r mode it (argument args 0) ready last log ∧
        value = outcome mode (log.find? (selects r mode)) ∧
        f = {last with contexts := h.contexts} := by
  rw [public_iff live link]
  simp only [ArrayPublic.observe,algorithm,first_match]
  constructor
  · rintro ⟨_,⟨_,_,_,before,history,ans⟩,back⟩
    exact ⟨_,_,_,_,before,history,ans,back⟩
  · rintro ⟨_,_,_,_,before,history,ans,back⟩
    exact ⟨_,⟨_,_,_,before,history,ans⟩,back⟩

/-- The public result is the last uncoerced answer, or the seed if
no callback ran. Each offset of the witnessed prefix satisfies
`accumulator_at` in the corresponding intermediate heaps. -/
theorem public_accumulator (live : Installed r h) (link : Linked r h Op.reduce.member fn) :
    Runs dispatch h (publicCall r Op.reduce.member recv args) f (.ok value) ↔
      ∃ ready it seeded init n mid log last,
        start dispatch r recv (argument args 0) (enter h r fn) ready (.ok it) ∧
        ((args[1]? = some init ∧ n = 0 ∧ seeded = ready) ∨
         (args[1]? = none ∧ n = 1 ∧ stepValue dispatch r it ready seeded (.ok (some init)))) ∧
        foldPlan.Prefix dispatch r it (argument args 0) init n seeded mid log value ∧
        stepValue dispatch r it mid last (.ok none) ∧
        value = (log.getLast?.map Prod.snd).getD init ∧
        f = {last with contexts := h.contexts} := by
  rw [public_iff live link]
  simp only [ArrayPublic.observe,algorithm,reduce,followed_ok]
  constructor
  · rintro ⟨_,⟨_,_,before,_,⟨init,n⟩,seeded,fold⟩,back⟩
    obtain ⟨_,_,pre,done,ans⟩ := fold_ok.mp fold
    exact ⟨_,_,_,_,_,_,_,_,before,seed_ok.mp seeded,pre,done,ans,back⟩
  · rintro ⟨_,_,_,init,n,_,_,_,before,seeded,pre,done,ans,back⟩
    exact ⟨_,⟨_,_,before,_,(init,n),seed_ok.mpr seeded,fold_ok.mpr ⟨_,_,pre,done,ans⟩⟩,back⟩

end Ecma262.Runtime.IteratorVisitAudit
