module

public import Ecma262.CollectionKeys.Combine
public import Ecma262.Runtime.JobCallback.Laws

@[expose] public section

namespace Ecma262.CollectionKeys.Grouping
open Collections Ecma262.Runtime

variable {h f : Heap} {δ : Dispatch} {r : Realm} {it : IteratorRecord}
  {groups : Groups Value} {key item : Value}

def asEntries (groups : Groups Value) : Entries (List Value) :=
  groups.map some

theorem group_update (groups : Groups Value) (key item : Value) :
    asEntries (addToGroup (canon key) item groups) =
      put key (((lookup key (asEntries groups)).getD []) ++ [item]) (asEntries groups) := by
  induction groups with
  | nil => rfl
  | cons pair groups ih =>
    obtain ⟨k,vs⟩ := pair
    by_cases same : canon key = k
    · subst k; simp [addToGroup,asEntries,lookup,put]
    · simp [addToGroup,asEntries,lookup,put,same,Ne.symm same] at ih ⊢
      exact ih

theorem canonical_update (ok : Valid (asEntries groups)) (key item : Value) :
    Valid (asEntries (addToGroup (canon key) item groups)) := by
  rw [group_update]; exact ok.put_key _ _

theorem payload (groups : Groups Value) (key item query : Value) :
    lookup query (asEntries (addToGroup (canon key) item groups)) =
      if key.sameValueZero query then
        some (((lookup key (asEntries groups)).getD []) ++ [item])
      else lookup query (asEntries groups) := by
  rw [group_update,lookup_updated]

theorem no_return {e : Abrupt} {a : α}
    (run : Runs δ h (it.close r (.error e)) f (.ok a)) : False := by
  unfold IteratorRecord.close IteratorRecord.closeWith at run
  obtain ⟨_,reply,_,tail⟩ := normal run
  rw [EnvironmentRecords.finish_iff] at tail
  have impossible := tail.2
  cases e <;> try contradiction
  cases reply with
  | error e => contradiction
  | ok result =>
    rcases result with _|v
    · contradiction
    · cases v <;> contradiction

theorem close_failure {a : α} {err : Fault} :
    ¬Runs δ h (do
      let obj ← alloc {base := Ordinary.create (some (r.errorProto (.native err))),errorData := true}
      it.close r (.error (.thrown (.object obj)))) f (.ok a) := by
  intro run
  obtain ⟨_,_,_,close⟩ := normal run
  exact no_return close

theorem computed {work : Program Value} {v : Value}
    (run : Runs δ h (it.onAbrupt r (Program.bind work fun k => return canon k)) f (.ok v)) :
    ∃ k, v = canon k ∧ Runs δ h work f (.ok k) := by
  unfold IteratorRecord.onAbrupt at run
  obtain ⟨m,result,initial,last⟩ := normal run
  obtain ⟨answer,eq,actual⟩ := JobCallback.uncapture initial
  cases eq
  cases result with
  | ok val =>
    cases last
    obtain ⟨_,k,called,done⟩ := normal actual
    cases done
    exact ⟨_,rfl,called⟩
  | error e => cases e <;> first | exact False.elim (no_return last) | exact False.elim (close_failure last)

abbrev State := Nat × Groups Value

def step (r : Realm) (it : IteratorRecord) (cb : Value)
    (overflow : Program (State ⊕ Groups Value)) : State → Program (State ⊕ Groups Value)
  | (i,groups) => do
    if i ≥ (2^53-1 : Nat) then return ← overflow
    let some item ← it.takeValue r | return .inr groups
    let name ← it.onAbrupt r do
      return canon (← call cb .undefined [item,.number (Number.ofInt i)])
    return .inl (i+1,addToGroup name item groups)

variable {cb items : Value} {overflow : Program (State ⊕ Groups Value)}

/-- The overflow branch can only throw or fail to terminate. -/
def Fails (δ : Dispatch) (overflow : Program α) :=
  ∀ h f a, ¬Runs δ h overflow f (.ok a)

theorem step_ok {state : State} {answer : State ⊕ Groups Value}
    (fails : Fails δ overflow) (ok : Valid (asEntries state.2))
    (run : Runs δ h (step r it cb overflow state) f (.ok answer)) :
    match answer with
    | .inl more => Valid (asEntries more.2)
    | .inr groups => Valid (asEntries groups) := by
  obtain ⟨i,groups⟩ := state
  rw [step] at run
  split at run
  · exact False.elim (fails _ _ _ run)
  obtain ⟨m,result,_,tail⟩ := normal run
  cases result with
  | none => cases tail; exact ok
  | some item =>
    obtain ⟨_,k,observe,last⟩ := normal tail
    obtain ⟨v,rfl,_⟩ := computed observe
    cases last
    exact canonical_update ok v item

theorem accumulate {state : State} (fail : Fails δ overflow)
    (ok : Valid (asEntries state.2))
    (run : Runs δ h (Program.repeatFrom state (step r it cb overflow)) f (.ok groups)) :
    Valid (asEntries groups) := by
  let invariant := fun (_ : Heap) (state : State) (_ : Heap) (out : Outcome (Groups Value)) =>
    Valid (asEntries state.2) → ∀ ys, out = .ok ys → Valid (asEntries ys)
  have result : invariant h state f (.ok groups) := by
    refine EnvironmentRecords.iterate invariant ?_ ?_ ?_ (Conventions.repeat_iff.mp run)
    · intro _ _ _ _ one good _ eq; cases eq
      exact step_ok fail good one
    · intro _ _ _ _ _ _ _ bad; contradiction
    · intro _ _ _ _ _ _ one rest good
      exact rest (step_ok fail good one)
  exact result ok groups rfl

theorem canonical_groups
    (run : Runs δ h (groupBy r items cb (fun value => return canon value)) f (.ok groups)) :
    Valid (asEntries groups) := by
  unfold groupBy at run
  obtain ⟨_,_,_,rest⟩ := normal run
  obtain ⟨_,allowed,_,tail⟩ := normal rest
  cases allowed with
  | false => cases tail
  | true =>
    obtain ⟨m,it,_,loop⟩ := normal tail
    exact accumulate (r := r) (it := it) (cb := cb) (state := (0,[]))
      (overflow := closeWithError r it .typeError)
      (fun _ _ _ => close_failure) Valid.nil loop

theorem mapped_keys (groups : Groups Value) (value : Value → List Value → Value) :
    keys (groups.map (fun (k,vs) => some (k,value k vs))) = keys (asEntries groups) := by
  induction groups with
  | nil => rfl
  | cons head groups ih =>
    obtain ⟨k,vs⟩ := head
    simp [asEntries] at ih ⊢
    exact ih

/-- List-to-array conversion changes group payloads but does not affect
key order, uniqueness or canonicalization. -/
theorem grouped (run : Runs δ h (groupBy r items cb (fun value => return canon value)) f (.ok groups))
    (elementArray : Value → List Value → ObjectId) :
    Valid (groups.map (fun (k,vs) => some (k,Value.object (elementArray k vs)))) := by
  have ok := canonical_groups run
  have eq := mapped_keys groups (fun k vs => .object (elementArray k vs))
  exact ⟨by rw [eq]; exact ok.unique,by rw [eq]; exact ok.canonical⟩

end Ecma262.CollectionKeys.Grouping
