module

public import Ecma262.Runtime.Conventions

@[expose] public section

namespace Ecma262.SpecificationTypes

/-- An enum is distinguished solely by its name. The permitted names
for each field form a separate type. -/
abbrev Enum := String

inductive CompletionType
  | normal | breakLoop | continueLoop | returnValue | throwValue
  deriving DecidableEq

def CompletionType.name : CompletionType → Enum
  | .normal => "normal"
  | .breakLoop => "break"
  | .continueLoop => "continue"
  | .returnValue => "return"
  | .throwValue => "throw"

theorem CompletionType.distinct (a b : CompletionType) : a.name = b.name ↔ a = b := by
  cases a <;> cases b <;> decide

/-- A field schema parameterized by the algorithm's non-completion
value domain. The enum ~empty~ is represented by none. The table's
target restriction holds even for records outside statement evaluation. -/
structure CompletionRecord (α : Type) where
  kind : CompletionType
  value : Option α
  target : Option JSString
  directed : target ≠ none → kind = .breakLoop ∨ kind = .continueLoop

namespace CompletionRecord

def normal (v : Option α) : CompletionRecord α := ⟨.normal,v,none,by simp⟩
def thrown (v : Value) : CompletionRecord Value := ⟨.throwValue,some v,none,by simp⟩
def returned (v : Value) : CompletionRecord Value := ⟨.returnValue,some v,none,by simp⟩

/-- The assertion about nonempty returns and throws in UpdateEmpty is
informative. The algorithm itself has a result even outside that invariant. -/
def update (r : CompletionRecord α) (v : Option α) : CompletionRecord α :=
  match r.value with
  | some _ => r
  | none => {r with value := v}

theorem update_fields (r : CompletionRecord α) (v : Option α) :
    (r.update v).kind = r.kind ∧ (r.update v).target = r.target ∧
      (r.update v).value = (r.value.or v) := by
  cases r with
  | mk _ x _ _ => cases x <;> exact ⟨rfl,rfl,rfl⟩

def statement : Completion → CompletionRecord Value
  | .normal v => normal v
  | .breakLoop v t => ⟨.breakLoop,v,t,fun _ => .inl rfl⟩
  | .continueLoop v t => ⟨.continueLoop,v,t,fun _ => .inr rfl⟩
  | .throw v => thrown v
  | .returnValue v => returned v

def decode (r : CompletionRecord Value) : Option Completion :=
  match r.kind with
  | .normal => some (.normal r.value)
  | .breakLoop => some (.breakLoop r.value r.target)
  | .continueLoop => some (.continueLoop r.value r.target)
  | .throwValue => r.value.map Completion.throw
  | .returnValue => r.value.map Completion.returnValue

def statementShape (r : CompletionRecord Value) : Prop :=
  r.kind = .returnValue ∨ r.kind = .throwValue → r.value ≠ none

theorem decode_iff (r : CompletionRecord Value) (c : Completion) :
    r.decode = some c ↔ statement c = r := by
  constructor
  · obtain ⟨k,v,t,h⟩ := r
    cases k <;> cases t <;> cases v <;> simp [decode] <;> rintro rfl <;> first | rfl | exact (by simp at h)
  · rintro rfl
    cases c <;> rfl

theorem statement_iff (r : CompletionRecord Value) :
    (∃ c, statement c = r) ↔ r.statementShape := by
  simp only [← decode_iff]
  obtain ⟨k,v,t,h⟩ := r
  cases k <;> cases v <;> simp [statementShape,decode]

theorem statement_update (c : Completion) (v : Value) :
    statement (c.updateEmpty v) = (statement c).update (some v) := by
  cases c with
  | normal x | breakLoop x _ | continueLoop x _ => cases x <;> rfl
  | _ => rfl

theorem unwrap (c : Completion) (rest : Option Value → Runtime.Statement) :
    Runtime.Conventions.question c rest =
      if (statement c).kind = .normal then rest (statement c).value else .done c := by
  cases c <;> rfl

end CompletionRecord
end Ecma262.SpecificationTypes
