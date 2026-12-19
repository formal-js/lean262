module

public import Ecma262.Runtime.ZipAudit.Padding
public import Ecma262.Runtime.ZipAudit.Row

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ZipAudit
open Zip

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {keyed : Bool} {input raw : Value} {obj : ObjectId}
    {δ : Dispatch} {h final : Heap} {z : ZipState} {keys : Option (List Key)}
    {its : List IteratorRecord} {pad : Option ObjectId} {m : ZipMode} {vs : List Value}

/-- Indexing the keys and padding never needs a fallback, and a resumed
non-empty zip has at least one open occurrence. -/
structure Valid (z : ZipState) : Prop where
  keys : ∀ ks, z.keys = some ks → ks.length = z.slots.length
  padding : z.mode = .longest → z.padding.length = z.slots.length
  nulls : none ∈ z.slots → z.mode = .longest
  live : z.slots ≠ [] → z.slots.filterMap id ≠ []

/-- Read the next member from the outer iterable. A failure at this
point closes the acquired records alone. A failure flattening the
member closes them first, then the outer iterator. -/
def acquire (r : Realm) (outer : IteratorRecord) (its : List IteratorRecord) :
    Program (List IteratorRecord ⊕ List IteratorRecord) := do
  let some item ← ifAbruptCloseIterators r its (outer.takeValue r) | return .inr its
  let it ← ifAbruptCloseIterators r (outer :: its) (getIteratorFlattenable r item false)
  return .inl (its ++ [it])

def collect (r : Realm) (keyed : Bool) (obj : ObjectId) (input : Value) :
    Program (Option (List Key) × List IteratorRecord) :=
  if keyed then do
    let (ks,its) ← Program.bind (invoke obj .ownKeys) (select r obj [] [])
    return (some ks,its)
  else do
    let outer ← getSyncIterator r input
    let its ← Program.repeatFrom [] (acquire r outer)
    return (none,its)

def pads (r : Realm) (m : ZipMode) (pad : Option ObjectId) (keys : Option (List Key))
    (its : List IteratorRecord) : Program (List Value) :=
  match m,pad,keys with
  | .longest,none,_ => .done (List.replicate its.length .undefined)
  | .longest,some obj,none => do
    let it ← ifAbruptCloseIterators r its (getSyncIterator r (.object obj))
    fill r its it its.length
  | .longest,some obj,some ks => padKeys r obj its [] ks
  | _,_,_ => .done []

def prepare (r : Realm) (keyed : Bool) (input raw : Value) : Program ZipState := do
  let obj ← requireObject input
  let opts ← getOptionsObject raw
  let (m,pad) ← Program.bind (get opts (key "mode")) (readMode opts)
  let (keys,its) ← collect r keyed obj input
  let padding ← pads r m pad keys its
  return ⟨its.map some,m,padding,keys⟩

/-- Both entry points finish *all* option, input and padding work before
creating the helper. No step is taken on an acquired component here. -/
theorem start (r : Realm) (keyed : Bool) (input raw : Value) :
    Zip.start r keyed input raw =
      Program.bind (prepare r keyed input raw) (fun z => createIteratorHelper r (.zip z)) := by
  simp only [Zip.start,prepare,ZipAudit.options,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    Program.bind_assoc]
  congr 1
  funext obj
  congr 1
  funext opts
  congr 1
  funext value
  congr 1
  funext state; rcases state with ⟨m,pad⟩
  cases keyed <;>
    simp only [collect,Bool.false_eq_true,ite_false,ite_true,ZipAudit.keyed,Zip.inputs,
      show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  · congr 1; funext it
    congr 1; funext its
    cases m <;> cases pad <;> simp only [pads,ZipAudit.padding] <;> rfl
  · congr 1; funext ks
    congr 1; funext answer; rcases answer with ⟨keys,its⟩
    cases m <;> cases pad <;> simp only [pads,padKeys_eq] <;> rfl

private theorem collect_keys
    (run : Runs δ h (collect r keyed obj input) final (.ok (keys,its))) :
    ∀ ks, keys = some ks → ks.length = its.length := by
  cases keyed
  · obtain ⟨_,_,_,tail⟩ := normal_iff.mp run
    obtain ⟨_,_,_,done⟩ := normal_iff.mp tail
    cases done; intro ks eq; contradiction
  · obtain ⟨_,⟨ks,its⟩,head,done⟩ := normal_iff.mp run
    cases done
    rw [← ZipAudit.keyed] at head
    intro ys eq; cases eq; exact keyed_length head

theorem prepare_valid (found : Runs δ h (prepare r keyed input raw) final (.ok z)) :
    Valid z ∧ z.keys.isSome = keyed ∧ none ∉ z.slots := by
  obtain ⟨_,obj,_,rest⟩ := normal_iff.mp found
  obtain ⟨_,opts,_,rest⟩ := normal_iff.mp rest
  obtain ⟨_,⟨m,pad⟩,_,rest⟩ := normal_iff.mp rest
  obtain ⟨_,⟨keys,its⟩,head,rest⟩ := normal_iff.mp rest
  obtain ⟨_,vs,padding,done⟩ := normal_iff.mp rest
  cases done
  have sizes := collect_keys head
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro ks eq
    exact (sizes ks eq).trans (List.length_map ..).symm
  · intro longest
    change m = .longest at longest
    subst m
    change vs.length = (its.map some).length
    rw [List.length_map]
    cases pad with
    | none => cases padding; simp
    | some obj =>
      cases keys with
      | none =>
        obtain ⟨_,_,_,tail⟩ := normal_iff.mp padding
        exact fill_length tail
      | some ks =>
        have len := keyed_padding_length padding
        simpa only [List.length_nil,Nat.zero_add,sizes ks rfl] using len
  · simp
  · cases its <;> simp
  · cases keyed
    · obtain ⟨_,_,_,tail⟩ := normal_iff.mp head
      obtain ⟨_,_,_,done⟩ := normal_iff.mp tail
      cases done; rfl
    · obtain ⟨_,⟨ks,its⟩,_,done⟩ := normal_iff.mp head
      cases done; rfl
  · simp

end Ecma262.Runtime.ZipAudit
