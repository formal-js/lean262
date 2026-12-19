module

public import Ecma262.Runtime.IteratorVisitAudit.Public

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit
open ReferenceRecords
open ArgumentAudit (stepValue)
open IteratorFn (Visit)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev Log := List (Value × Value)

variable {p : Plan α σ} {δ : Dispatch} {r : Realm} {it : IteratorRecord}
  {cb : Value} {n j : Nat} {h f : Heap} {a b : α} {v ans : Value} {log : Log}

/-- Unlike a mere membership result, this exposes the exact heaps
handed across both sides of a particular call and threads them back
into the surrounding record of evaluations. -/
theorem Plan.Prefix.split_at (pre : p.Prefix δ r it cb a n h f log b)
    (atJ : log[j]? = some (v,ans)) :
    ∃ beforeStep got after state next,
      p.Prefix δ r it cb a n h beforeStep (log.take j) state ∧
      stepValue δ r it beforeStep got (.ok (some v)) ∧
      dispatchCall δ cb .undefined (p.args state v (counter (n+j))) got after (.ok ans) ∧
      p.decide state v ans = .inl next ∧
      p.Prefix δ r it cb next (n+j+1) after f (log.drop (j+1)) b := by
  induction pre generalizing j with
  | nil => simp at atJ
  | cons first later ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at atJ
      obtain ⟨rfl,rfl⟩ := atJ
      obtain ⟨_,take,call,go⟩ := first
      exact ⟨_,_,_,_,_,.nil,take,call,go,later⟩
    | succ j =>
      obtain ⟨_,_,_,_,_,early,take,call,go,rest⟩ := ih (j := j) atJ
      rw [Nat.add_right_comm _ 1 j,Nat.add_assoc] at call
      rw [Nat.add_right_comm _ 1 j,Nat.add_assoc _ j 1] at rest
      exact ⟨_,_,_,_,_,.cons first early,take,call,go,rest⟩

/-- An invariant of the iterator and callback effects survives any
successful prefix, including prefixes whose callbacks mutate the
receiver. It suffices to check reachable states satisfying P. -/
theorem Plan.Prefix.invariant (pre : p.Prefix δ r it cb a n h f log b)
    (P : Heap → Prop) (init : P h)
    (take : ∀ {x y v}, P x → stepValue δ r it x y (.ok (some v)) → P y)
    (call : ∀ {x y state v i answer}, P x →
      dispatchCall δ cb .undefined (p.args state v (counter i)) x y (.ok answer) → P y) :
    P f := by
  induction pre with
  | nil => exact init
  | cons first _ ih =>
    obtain ⟨_,got,act,_⟩ := first
    exact ih (call (take init got) act)

/-- The initial accumulator is used at offset zero only. For every
later position the actual uncoerced preceding callback result is used. -/
def preceding (init : Value) (log : Log) (j : Nat) : Value :=
  ((log.take j).getLast?.map Prod.snd).getD init

theorem preceding_zero : preceding init log 0 = init := rfl

theorem preceding_succ (prior : log[j]? = some (v,ans)) :
    preceding init log (j+1) = ans := by
  simp [preceding,List.getLast?_take,prior]

theorem accumulator_at {init last : Value}
    (pre : foldPlan.Prefix δ r it cb init n h f log last)
    (atJ : log[j]? = some (v,ans)) :
    ∃ beforeStep got after,
      foldPlan.Prefix δ r it cb init n h beforeStep (log.take j) (preceding init log j) ∧
      stepValue δ r it beforeStep got (.ok (some v)) ∧
      dispatchCall δ cb .undefined [preceding init log j,v,.number (counter (n+j))]
        got after (.ok ans) ∧
      foldPlan.Prefix δ r it cb ans (n+j+1) after f (log.drop (j+1)) last := by
  obtain ⟨_,_,_,_,_,early,take,act,eq,rest⟩ := pre.split_at atJ
  change (Sum.inl ans : Value ⊕ Value) = .inl _ at eq
  cases eq
  rw [last_answer early] at act early
  exact ⟨_,_,_,early,take,act,rest⟩

theorem accumulator_next {init last prevInput prev : Value}
    (pre : foldPlan.Prefix δ r it cb init n h f log last)
    (prior : log[j]? = some (prevInput,prev))
    (atJ : log[j+1]? = some (v,ans)) :
    ∃ got after, dispatchCall δ cb .undefined [prev,v,.number (counter (n+j+1))]
      got after (.ok ans) := by
  obtain ⟨_,_,_,_,_,act,_⟩ := accumulator_at pre atJ
  rw [preceding_succ prior,←Nat.add_assoc] at act
  exact ⟨_,_,act⟩

/-- If the reducer fails after a successful prefix, the argument at
that failing position still uses the last successful accumulator.
The final heap includes any cleanup effects. -/
theorem failed_accumulator {init : Value}
    (bad : foldPlan.walk δ r it cb init n h f (.error err)) :
    ∃ mid log, foldPlan.Prefix δ r it cb init n h mid log (preceding init log log.length) ∧
      (stepValue δ r it mid f (.error err) ∨
       ∃ got x, stepValue δ r it mid got (.ok (some x)) ∧
         ArrayFrom.guarded δ r it (dispatchCall δ cb .undefined
           [preceding init log log.length,x,.number (counter (n+log.length))])
           got f (.error err)) := by
  obtain ⟨mid,log,_,pre,err⟩ := fold_error.mp bad
  refine ⟨mid,log,?_⟩
  simp only [preceding,List.take_length]
  rw [←last_answer pre]
  exact ⟨pre,err⟩

end Ecma262.Runtime.IteratorVisitAudit
