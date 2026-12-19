module

public import Ecma262.Runtime.IteratorVisitAudit.Turn

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit.Plan
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Each pair records one yielded value and the value returned by its
callback. Only continuing rounds appear here. A short circuit has its
own terminal step so no later result is read. -/
inductive Prefix (p : Plan α σ) (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value) :
    α → Nat → Heap → Heap → List (Value × Value) → α → Prop where
  | nil : Prefix p δ r it cb acc n h h [] acc
  | cons (first : p.move δ r it cb acc n h mid v ans next)
      (rest : Prefix p δ r it cb next (n+1) mid f log last) :
      Prefix p δ r it cb acc n h f ((v,ans) :: log) last

def terminal (p : Plan α σ) (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value)
    (acc : α) (n : Nat) : Effect Value :=
  fun h f out => match out with
    | .ok value => p.normal δ r it cb acc n h f value
    | .error e => p.failed δ r it cb acc n h f e

def walk (p : Plan α σ) (δ : Dispatch) (r : Realm) (it : IteratorRecord) (cb : Value)
    (acc : α) (n : Nat) : Effect Value :=
  fun h f out => ∃ mid log last, p.Prefix δ r it cb acc n h mid log last ∧
    p.terminal δ r it cb last (n+log.length) mid f out

variable {p : Plan α σ} {δ : Dispatch} {r : Realm} {it : IteratorRecord}
  {cb : Value} {n : Nat} {h mid f : Heap} {acc next last : α} {v ans : Value}
  {out : Outcome Value} {log : List (Value × Value)}

theorem terminal.walk (done : p.terminal δ r it cb acc n h f out) :
    p.walk δ r it cb acc n h f out := ⟨h,[],acc,.nil,done⟩

theorem move.walk (first : p.move δ r it cb acc n h mid v ans next)
    (later : p.walk δ r it cb next (n+1) mid f out) :
    p.walk δ r it cb acc n h f out := by
  obtain ⟨_,_,_,earlier,stop⟩ := later
  refine ⟨_,_,_,.cons first earlier,?_⟩
  rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm _ _ 1]
  exact stop

theorem Prefix.at_position {j : Nat} (pre : p.Prefix δ r it cb acc n h f log last)
    (observed : log[j]? = some (v,ans)) :
    ∃ a got b state,
      ArgumentAudit.stepValue δ r it a got (.ok (some v)) ∧
      dispatchCall δ cb .undefined (p.args state v (counter (n+j))) got b (.ok ans) := by
  induction pre generalizing j with
  | nil => simp at observed
  | cons first _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at observed
      obtain ⟨rfl,rfl⟩ := observed
      obtain ⟨got,take,act,_⟩ := first
      exact ⟨_,_,_,_,take,act⟩
    | succ j =>
      have result := ih (j := j) observed
      rw [Nat.add_right_comm _ 1 j,Nat.add_assoc] at result
      exact result

/-- The equivalence holds for every finite run. No termination assumption
and no artificial bound on the trace length or counter is involved. -/
theorem run_walk {body : σ → Program (σ ⊕ Value)}
    (same : ∀ a i, run δ (body (p.pack a (counter i))) = p.round δ r it cb a i)
    (acc : α) (n : Nat) :
    run δ (Program.repeatFrom (p.pack acc (counter n)) body) = p.walk δ r it cb acc n := by
  funext h f out
  apply propext
  rw [run,Conventions.repeat_iff]
  constructor
  · intro proof
    have all := EnvironmentRecords.iterate
      (fun h state f out => ∀ a i, state = p.pack a (counter i) → p.walk δ r it cb a i h f out)
      (by
        intro x y state v act a i eq
        subst state
        change run δ _ _ _ _ at act
        rw [same,stop] at act
        exact terminal.walk act)
      (by
        intro x y state e act a i eq
        subst state
        change run δ _ _ _ _ at act
        rw [same,abrupt] at act
        exact terminal.walk act)
      (by
        intro x y z state next out act ih a i eq
        subst state
        change run δ _ _ _ _ at act
        rw [same,more] at act
        obtain ⟨_,_,b,one,eq⟩ := act
        exact one.walk (ih b _ eq)) proof
    exact all acc n rfl
  · rintro ⟨_,_,_,pre,endStep⟩
    induction pre with
    | nil =>
      cases out with
      | ok v =>
        apply Repeats.stop
        change run δ _ _ _ _
        rw [same,stop]; exact endStep
      | error e =>
        apply Repeats.abrupt
        change run δ _ _ _ _
        rw [same,abrupt]; exact endStep
    | cons first _ ih =>
      rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm _ _ 1] at endStep
      refine Repeats.more ?_ (ih endStep)
      change run δ _ _ _ _
      rw [same,more]
      exact ⟨_,_,_,first,rfl⟩

end Ecma262.Runtime.IteratorVisitAudit.Plan
