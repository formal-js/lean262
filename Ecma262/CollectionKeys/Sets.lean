module

public import Ecma262.CollectionKeys.Base

@[expose] public section

namespace Ecma262.CollectionKeys
open Collections

variable {α ι : Type} {xs : Entries α} {k : Value} {v : α} {i j : Cursor}

theorem scan_key {n : Nat} (step : scan n xs = (some (k,v),j)) :
    some (k,v) ∈ xs := by
  induction xs generalizing n with
  | nil => cases step
  | cons entry xs ih =>
    rcases entry with _|item
    · exact .tail _ (ih step)
    · cases step; exact .head _

theorem next_key (step : next xs i = (some (k,v),j)) : k ∈ keys xs := by
  cases i with
  | finished => cases step
  | active n =>
    exact mem_keys.mpr ⟨v,List.mem_of_mem_drop (scan_key (n := n) step)⟩

theorem Valid.iterated (ok : Valid xs) (step : next xs i = (some (k,v),j)) :
    canon k = k ∧ lookup k xs = some v := by
  have mem := next_key step
  have eq := ok.canonical k mem
  refine ⟨eq,ok.lookup_iff.mpr ?_⟩
  rw [eq]
  cases i with
  | finished => cases step
  | active n => exact List.mem_of_mem_drop (scan_key (n := n) step)

theorem has_add (xs : SetData) (k query : Value) :
    setHas (setAdd xs k) query = (k.sameValueZero query || setHas xs query) := by
  rw [set_has,set_has,set_add,has,has,lookup_updated]
  cases k.sameValueZero query <;> simp

theorem Valid.has_delete {xs : SetData} (ok : Valid xs) (k query : Value) :
    setHas (delete k xs).2 query = (!k.sameValueZero query && setHas xs query) := by
  rw [set_has,set_has,has,has,ok.lookup_deleted]
  cases k.sameValueZero query <;> simp

/-- A set operation may traverse an arbitrary set-like object that
returns duplicates, negative zero, NaN, or mutates the receiver. Only
the accumulated result must stay well formed between requests. -/
def validStage : Stage ι → Prop
  | .walk _ _ result | .iterate _ _ result | .newSet result => Valid result
  | .flag _ | .closeFalse _ => True

/-- Constraints on user responses are needed only for GetIterator
because two operations copy the receiver after obtaining the iterator.
For later steps every answer and every mutated receiver are admitted. -/
def validAction (obtained : ι → SetData → Prop) : Action ι → Prop
  | .getIterator resume => ∀ it current, obtained it current → validStage (resume it current)
  | .has _ resume => ∀ answer, validStage (resume answer)
  | .stepIterator _ resume => ∀ current value, validStage (resume current value)
  | .closeIterator _ stage => validStage stage
  | .returnFlag _ => True
  | .createSet data => Valid data

def validState (obtained : ι → SetData → Prop) : Stage ι ⊕ Action ι → Prop
  | .inl stage => validStage stage
  | .inr a => validAction obtained a

theorem valid_key (it : ι) (op : Keys) {out : SetData} (ok : Valid out)
    (current : SetData) (v : Option Value) :
    validStage (afterKey it op out current v) := by
  cases v with
  | none => cases op <;> first | exact ok | trivial
  | some k =>
    cases op <;> cases hit : setHas current k <;> simp only [afterKey,hit,↓reduceIte,
      Bool.false_eq_true] <;>
      first | exact ok | trivial | exact ok.add _ | exact ok.delete_key _

theorem valid_step {stage : Stage ι} (ok : validStage stage)
    (obtained : ι → SetData → Prop) (current : SetData) :
    validAction obtained (advance current stage) := by
  cases stage with
  | flag => trivial
  | newSet => exact ok
  | closeFalse => trivial
  | iterate it op result => exact valid_key it op ok
  | walk op cursor out =>
    change Valid out at ok
    cases op <;> simp only [advance] <;> split <;>
      first | exact ok | trivial |
        (intro answer; cases answer <;>
          first | trivial | exact ok | exact ok.add _ | exact ok.delete_key _)

theorem valid_start (op : SetOp) (current : SetData) (size : Cardinality)
    (obtained : ι → SetData → Prop)
    (before : op = .difference → Valid current)
    (after : op = .union ∨ op = .symmetricDifference → ∀ it xs, obtained it xs → Valid xs) :
    validState obtained (start op current size) := by
  cases op <;> simp only [start]
  · split
    · exact before rfl
    · exact fun _ _ _ => before rfl
  · split
    · exact Valid.nil
    · exact fun _ _ _ => Valid.nil
  · split
    · exact Valid.nil
    · exact fun _ _ _ => Valid.nil
  · split
    · exact Valid.nil
    · trivial
  · split
    · exact fun _ _ _ => Valid.nil
    · trivial
  · exact after (.inr rfl)
  · exact after (.inl rfl)

end Ecma262.CollectionKeys
