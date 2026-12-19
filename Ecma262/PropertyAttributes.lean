module

public import Ecma262.PropertyAttributes.Validation
public import Ecma262.Runtime.Descriptor

@[expose] public section

namespace Ecma262.PropertyAttributes
open Ecma262.Runtime

theorem existing_no_change (o : Ordinary) (k : Key) (p : Property) (found : o.own k = some p) :
    o.put k p = o := by
  have member := (o.domain k).mpr (by rw [found]; rfl)
  have same : (fun j => if j = k then some p else o.own j) = o.own := by
    funext j
    split
    · subst j; exact found.symm
    · rfl
  simp only [Ordinary.put,ite_eq_left member,same]

/-- Success, failure, and resulting state including creation order.
The same field test handles IsCompatiblePropertyDescriptor, for which
no object needs to be modified. -/
theorem definition (o : Ordinary) (k : Key) (d : Descriptor) :
    o.defineOwnProperty k d =
      match Record.validate o.extensible (.read d) (o.own k) with
      | none => (false,o)
      | some q => (true,o.put k q) := by
  rw [Record.validate_eq]
  rfl

theorem no_fields (o : Ordinary) (k : Key) (p : Property)
    (found : o.own k = some p) (d : Descriptor) (empty : Record.read d = {}) :
    o.defineOwnProperty k d = (true,o) := by
  have same : Record.assign {} p = p := by obtain ⟨f,e,c⟩ := p; cases f <;> rfl
  have allowed : Record.acceptable {} p := by
    obtain ⟨f,e,c⟩ := p
    cases c <;> cases f <;> simp [Record.acceptable,Record.agrees,Record.data,Record.accessor]
  simp only [definition,empty,found,Record.validate,allowed,ite_true,same,existing_no_change o k p found]

theorem cannot_delete (o : Ordinary) (k : Key) (f : Fields) (e : Bool)
    (found : o.own k = some ⟨f,e,false⟩) : o.delete k = (false,o) := by
  simp [Ordinary.delete,found]

theorem cannot_set (o : ObjectId) (k : Key) (old value receiver : Value) (e c : Bool) :
    ordinarySetWithOwnDescriptor o k value receiver (some ⟨.data old false,e,c⟩) =
      .done false := rfl

theorem setter_arguments (o fn : ObjectId) (k : Key) (value receiver : Value)
    (g : Accessor) (e c : Bool) :
    ordinarySetWithOwnDescriptor o k value receiver (some ⟨.accessor g (some fn),e,c⟩) =
      (do let _ ← call (.object fn) receiver [value]; return true) := rfl

theorem getter_arguments (δ : Dispatch) (h after : Heap) (o fn : ObjectId)
    (k : Key) (receiver : Value) (s : Accessor) (e c : Bool)
    (found : Executes δ h (.invoke o (.own k)) after
      (.ok (some ⟨.accessor (some fn) s,e,c⟩)))
    (body : Runs δ after (call (.object fn) receiver []) finish result) :
    Runs δ h (ordinaryGet o k receiver) finish result := .step found body

end Ecma262.PropertyAttributes
