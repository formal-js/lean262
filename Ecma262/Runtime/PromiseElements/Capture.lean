module

public import Ecma262.Runtime.PromiseElements.Closures

@[expose] public section

namespace Ecma262.Runtime.PromiseElements
open PromiseAudit ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h f : Heap} {cap : PromiseCapability} {kind : Combinator} {results : RecordId}
    {index : Nat} {pair : ObjectId × ObjectId} {out : Outcome (ObjectId × ObjectId)}
local notation "dispatch" => ecmaDispatch initial opts host policy

abbrev Element (r : Realm) (h : Heap) (fn : ObjectId) (kind : Combinator)
    (cap : PromiseCapability) (results gate : RecordId) (index : Nat) (reject : Bool) :=
  Entry r h fn (.promiseClosure (.element kind cap results gate index reject)) JSString.empty 1 false

structure Captures (r : Realm) (kind : Combinator) (cap : PromiseCapability)
    (results : RecordId) (index : Nat) (h f : Heap) (pair : ObjectId × ObjectId)
    (gate : RecordId) : Prop where
  fresh : h.promiseRecords gate = none
  records : f.promiseRecords = (store h gate (.called false)).promiseRecords
  functions :
    let shape := fun fn reject =>
      h.objects fn = none ∧ Element r f fn kind cap results gate index reject
    match kind with
    | .all => shape pair.1 false ∧ pair.2 = cap.reject
    | .any => pair.1 = cap.resolve ∧ shape pair.2 true
    | .allSettled => pair.1 ≠ pair.2 ∧ shape pair.1 false ∧ shape pair.2 true
    | .race => False

theorem built_ok (p : built r kind cap results index h f out) :
    ∃ pair gate, out = .ok pair ∧ Captures r kind cap results index h f pair gate := by
  rcases p with ⟨_,gate,⟨_,fresh,rfl,eq⟩,more⟩|⟨_,⟨_,_,_,eq⟩,_⟩ <;> cases eq
  cases kind with
  | race => contradiction
  | all =>
    rcases more with ⟨_,fn,⟨_,free,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩ <;> cases eq
    exact ⟨_,gate,rfl,fresh,rfl,⟨free,closure_entry (closed ..)⟩,rfl⟩
  | any =>
    rcases more with ⟨_,fn,⟨_,free,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩ <;> cases eq
    exact ⟨_,gate,rfl,fresh,rfl,rfl,free,closure_entry (closed ..)⟩
  | allSettled =>
    rcases more with ⟨_,a,⟨_,free,rfl,eq⟩,tail⟩|⟨_,⟨_,_,_,eq⟩,_⟩ <;> cases eq
    rcases tail with ⟨_,b,⟨_,empty,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩ <;> cases eq
    have ne : a ≠ b := by rintro rfl; rw [closed] at empty; cases empty
    rw [unchanged _ _ _ _ _ ne.symm] at empty
    refine ⟨_,gate,rfl,fresh,rfl,ne,⟨free,closure_entry ?_⟩,empty,closure_entry (closed ..)⟩
    exact (unchanged _ _ _ _ _ ne).trans (closed ..)

theorem Captures.gate_open {gate : RecordId}
    (info : Captures r kind cap results index h f pair gate) :
    f.promiseRecords gate = some (.called false) := by
  rw [info.records,stored]

theorem Captures.preserved {gate id : RecordId} {p : PromiseRecord}
    (info : Captures r kind cap results index h f pair gate)
    (previous : h.promiseRecords id = some p) :
    id ≠ gate ∧ f.promiseRecords id = some p := by
  have ne : id ≠ gate := by rintro rfl; rw [info.fresh] at previous; cases previous
  exact ⟨ne,by simp only [info.records,store,ite_eq_right ne,previous]⟩

theorem callbacks_capture (p :
    Runs dispatch h (PromiseCombinators.callbacks r kind cap results index) f out) :
    ∃ pair gate, out = .ok pair ∧ Captures r kind cap results index h f pair gate := by
  rw [←run,run_callbacks,exact_callbacks] at p
  exact built_ok p

theorem withResults_iff {k : List Value → Nat → Effect α} {reply : Outcome α} :
    withResults results k h f reply ↔
      ∃ xs n, h.promiseRecords results = some (.results xs n) ∧ k xs n h f reply := by
  constructor
  · rintro (⟨_,p,⟨_,found,rfl,eq⟩,more⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    cases p <;> try contradiction
    exact ⟨_,_,found,more⟩
  · rintro ⟨xs,n,found,more⟩
    exact .inl ⟨h,.results xs n,⟨_,found,rfl,rfl⟩,more⟩

theorem update_iff {k : Unit → Effect α} {reply : Outcome α} {p q : PromiseRecord}
    (found : h.promiseRecords results = some p) :
    followed (PromiseAudit.update results q) k h f reply ↔ k () (store h results q) f reply := by
  constructor
  · rintro (⟨_,_,⟨_,_,rfl,eq⟩,more⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact more
  · exact fun more => .inl ⟨_,(),⟨_,found,rfl,rfl⟩,more⟩

theorem built_then {k : ObjectId × ObjectId → Effect α} {reply : Outcome α} :
    followed (built r kind cap results index) k h f reply ↔
      ∃ mid pair, built r kind cap results index h mid (.ok pair) ∧ k pair mid f reply := by
  constructor
  · rintro (ok|⟨_,bad,_⟩)
    · exact ok
    obtain ⟨_,_,eq,_⟩ := built_ok bad
    cases eq
  · exact .inl

end Ecma262.Runtime.PromiseElements
