module

public import Ecma262.Runtime.TypedCallbacks.Trace
public import Ecma262.Runtime.TypedIndex.Fixed

@[expose] public section

namespace Ecma262.Runtime.TypedCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items cb thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

variable {a : Visit} {x : Report} {log before after : List Report} {kept : List Value}

theorem Prefix.atIndex (trail : Prefix δ a i h (before ++ x :: after) final) :
    ∃ start m z f, Prefix δ a i h before start ∧
      Runs δ start (typedArrayGetElement a.obj (.ofInt (↑(i+before.length) : Int))) m (.ok x.value) ∧
      Runs δ m (call a.callback a.thisArg
        [x.value,.number (.ofInt (↑(i+before.length) : Int)),.object a.obj]) z (.ok x.answer) ∧
      write δ a (i+before.length) x.answer z f (.ok ()) ∧ stop a x = none ∧
      Prefix δ a (i+before.length+1) f after final := by
  induction before generalizing h i with
  | nil =>
    cases trail with
    | cons step more tail =>
      obtain ⟨m,z,read,act,put⟩ := step_iff.mp step
      exact ⟨_,_,_,_,.nil,read,act,put,more,tail⟩
  | cons x xs ih =>
    cases trail with
    | cons step more tail =>
      obtain ⟨start,m,z,f,past,rest⟩ := ih tail
      refine ⟨start,m,z,f,.cons step more past,?_⟩
      rw [show i + (x :: xs).length = i + 1 + xs.length by simp; omega]
      exact rest

theorem stop_iff : stop a x = some b ↔
    a.mode = .test (!b) ∧ x.answer.toBoolean a.realm.options.web = b := by
  cases m : a.mode with
  | test all =>
    cases all <;> cases b <;> cases t : x.answer.toBoolean a.realm.options.web <;> simp [stop,m,t]
  | _ => simp [stop,m]

theorem full (ordinary : ∀ b, a.mode ≠ .test b) :
    scan δ a i len kept h final (.ok v) ↔
      ∃ log m, log.length = len ∧ Prefix δ a i h log m ∧
        finish δ a (kept ++ log.flatMap (select a)) m final (.ok v) := by
  rw [scan_iff]
  constructor
  · rintro ⟨xs,m,le,steps,last⟩
    cases rem : len - xs.length with
    | zero =>
      rw [rem] at last
      cases last with
      | exhausted done => exact ⟨xs,m,by omega,steps,done⟩
    | succ n =>
      rw [rem] at last
      cases last with
      | decisive _ halt => exact (ordinary _ (stop_iff.mp halt).1).elim
  · rintro ⟨xs,m,rfl,steps,done⟩
    refine ⟨_,_,Nat.le_refl _,steps,?_⟩
    rw [Nat.sub_self]
    exact .exhausted done

/-- The captured count and the value supplied to each write are computed
from the pre-callback reads in source order, even for undefined reads. -/
def retained (r : Realm) (xs : List Report) : List Value :=
  (xs.filter (fun x => x.answer.toBoolean r.options.web)).map Report.value

theorem filter_list (filter : a.mode = .filter) :
    log.flatMap (select a) = retained a.realm log := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    cases yes : x.answer.toBoolean a.realm.options.web <;>
      simp [select,filter,yes,retained] at ih ⊢ <;> exact ih

theorem filter_iff (filter : a.mode = .filter) :
    scan δ a i len [] h final (.ok v) ↔
      ∃ log m, log.length = len ∧ Prefix δ a i h log m ∧
        ∃ z t, Runs δ m (typedArraySpeciesCreate a.realm a.obj
          [.number (.ofInt (retained a.realm log).length)]) z (.ok t) ∧
          emit δ a.realm t .undefined .undefined 0 (retained a.realm log) z final (.ok v) := by
  rw [full (by simp [filter])]
  simp only [filter_list filter,List.nil_append,finish,filter,followed_ok,species,run]

theorem mapped (map : a.mode = .map t) :
    write δ a i answer h final out ↔
      TypedIndex.setElement δ a.realm t (.ofInt i) answer h final out := by
  simp only [write,map,store,TypedIndex.run_set]

/-- The receiver was validated earlier. At a later visit, a detached
backing forces the callback argument to undefined without reducing the
snapshot count. This equivalence is for all callbacks and all outcomes. -/
theorem invalidated {view : TypedArraySlots} {b : BufferSlots}
    (found : h.objects a.obj = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (off : b.detached = true) (localView : b.growable = false) :
    scan δ a i (n+1) kept h final out ↔
      (followed (dispatchCall δ a.callback a.thisArg [.undefined,.number (.ofInt i),.object a.obj])
        (fun ans => react δ a i .undefined ans kept (scan δ a (i+1) n))) h final out := by
  have one : readElement δ a.obj i h = success .undefined h := by
    funext z result
    apply propext
    simp only [readElement,TypedIndex.run_get,TypedIndex.getElement,followed,
      TypedIndex.fixed_valid found typed seen slot localView,off,ite_true]
    simp [TypedWitness.outOfBounds,success]
  rw [scan]
  unfold followed
  rw [one]
  simp [success,and_assoc]

end Ecma262.Runtime.TypedCallbacks
