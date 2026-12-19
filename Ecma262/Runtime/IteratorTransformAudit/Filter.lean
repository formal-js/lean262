module

public import Ecma262.Runtime.IteratorTransformAudit.Trace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorTransformAudit
open ReferenceRecords
open ArgumentAudit (stepValue)
open CollectionAbrupt (Prefix)
open IteratorVisitAudit (counter counter_succ)
open LazyFn (Yield)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {fn x : Value}
    {i : Nat} {h f : Heap} {state : LazyState} {err : Abrupt}

def rejected (δ : Dispatch) (r : Realm) (it : IteratorRecord) (fn : Value)
    (h : Heap) (i : Nat) (f : Heap) (j : Nat) : Prop :=
  j = i+1 ∧ ∃ v reply, tested δ r it fn i h f v reply ∧ reply.toBoolean r.options.web = false

private theorem skip (i : Nat) (h f : Heap) (k : Number) :
    test δ r it fn (counter i) h f (.ok (.inl k)) ↔
    ∃ j, rejected δ r it fn h i f j ∧ k = counter j := by
  rw [test,followed_ok]
  constructor
  · rintro ⟨_,_|v,got,rest⟩
    · cases rest.2
    · obtain ⟨_,answer,call,decision⟩ := followed_ok.mp rest
      split at decision
      · cases decision.2
      · rename_i no
        obtain ⟨rfl,eq⟩ := decision
        cases eq
        exact ⟨i+1,⟨rfl,_,_,⟨_,got,ArrayFrom.guarded_ok.mp call⟩,
          Bool.eq_false_iff.mpr no⟩,counter_succ _⟩
  · rintro ⟨_,⟨rfl,v,answer,⟨_,got,call⟩,no⟩,rfl⟩
    refine ⟨_,some v,got,.inl ⟨_,answer,ArrayFrom.guarded_ok.mpr call,?_⟩⟩
    simp [no,success,counter_succ]

theorem filter_trace {out : Outcome Yield} :
    Runs δ h (lazyStep r (.filter it fn (previous i))) f out ↔
      ∃ mid j, Prefix (rejected δ r it fn) h i mid j ∧
        exit (test δ r it fn) (counter j) mid f out := by
  change run _ _ _ _ _ ↔ _
  rw [run_filter,resumed]
  exact trace skip

private theorem chosen :
    exit (test δ r it fn) (counter i) h f (.ok (some (x,state))) ↔
      state = .filter it fn (previous (i+1)) ∧
      ∃ reply, tested δ r it fn i h f x reply ∧ reply.toBoolean r.options.web = true := by
  change test _ _ _ _ _ _ _ (.ok (.inr _)) ↔ _
  rw [test,followed_ok]
  constructor
  · rintro ⟨_,_|v,got,rest⟩
    · cases rest.2
    · obtain ⟨_,answer,call,decision⟩ := followed_ok.mp rest
      split at decision
      · rename_i yes
        obtain ⟨rfl,eq⟩ := decision
        cases eq
        exact ⟨rfl,_,⟨_,got,ArrayFrom.guarded_ok.mp call⟩,yes⟩
      · cases decision.2
  · rintro ⟨rfl,reply,⟨_,got,call⟩,yes⟩
    refine ⟨_,some x,got,.inl ⟨_,reply,ArrayFrom.guarded_ok.mpr call,?_⟩⟩
    simp only [yes,ite_true]
    exact ⟨rfl,rfl⟩

/-- A filter yield consists exactly of a finite prefix of rejected
elements followed by the first accepted one. Every element in that
prefix contributes one to the mathematical counter. -/
theorem filter_yield :
    Runs δ h (lazyStep r (.filter it fn (previous i))) f (.ok (some (x,state))) ↔
      ∃ mid j, Prefix (rejected δ r it fn) h i mid j ∧
        state = .filter it fn (previous (j+1)) ∧
        ∃ reply, tested δ r it fn j mid f x reply ∧ reply.toBoolean r.options.web = true := by
  simp only [filter_trace,chosen]

private theorem finished :
    exit (test δ r it fn) (counter i) h f (.ok none) ↔ stepValue δ r it h f (.ok none) := by
  change test _ _ _ _ _ _ _ (.ok (.inr _)) ↔ _
  rw [test,followed_ok]
  constructor
  · rintro ⟨_,_|v,got,rest⟩
    · obtain ⟨rfl,_⟩ := rest; exact got
    · obtain ⟨_,_,_,decision⟩ := followed_ok.mp rest
      split at decision <;> cases decision.2
  · intro got; exact ⟨_,none,got,rfl,rfl⟩

theorem filter_exhausted :
    Runs δ h (lazyStep r (.filter it fn (previous i))) f (.ok none) ↔
      ∃ mid j, Prefix (rejected δ r it fn) h i mid j ∧ stepValue δ r it mid f (.ok none) := by
  simp only [filter_trace,finished]

def failed (δ : Dispatch) (r : Realm) (it : IteratorRecord) (fn : Value)
    (i : Nat) (h f : Heap) (err : Abrupt) : Prop :=
  stepValue δ r it h f (.error err) ∨
  ∃ mid v, stepValue δ r it h mid (.ok (some v)) ∧
    callback δ r it fn v (counter i) mid f (.error err)

private theorem test_failed :
    exit (test δ r it fn) (counter i) h f (.error err) ↔ failed δ r it fn i h f err := by
  change test _ _ _ _ _ _ _ (.error _) ↔ _
  rw [test,followed_error,failed]
  apply or_congr_right
  constructor
  · rintro ⟨_,_|v,got,rest⟩
    · cases rest.2
    · rcases followed_error.mp rest with bad | ⟨_,_,_,decision⟩
      · exact ⟨_,_,got,bad⟩
      · split at decision <;> cases decision.2
  · rintro ⟨_,v,got,bad⟩
    exact ⟨_,some v,got,.inr ⟨_,bad,rfl⟩⟩

theorem filter_error :
    Runs δ h (lazyStep r (.filter it fn (previous i))) f (.error err) ↔
      ∃ mid j, Prefix (rejected δ r it fn) h i mid j ∧ failed δ r it fn j mid f err := by
  simp only [filter_trace,test_failed]

theorem map_error :
    Runs δ h (lazyStep r (.map it fn (previous i))) f (.error err) ↔ failed δ r it fn i h f err := by
  change run _ _ _ _ _ ↔ _
  rw [run_map,resumed,mapped,followed_error,failed]
  apply or_congr_right
  constructor
  · rintro ⟨_,_|v,got,rest⟩
    · cases rest.2
    · rcases followed_error.mp rest with bad | ⟨_,_,_,_,eq⟩
      · exact ⟨_,_,got,bad⟩
      · contradiction
  · rintro ⟨_,v,got,bad⟩
    exact ⟨_,some v,got,.inr ⟨_,bad,rfl⟩⟩

end Ecma262.Runtime.IteratorTransformAudit
