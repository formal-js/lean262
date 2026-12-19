module

public import Ecma262.PropertyAttributes.Record

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.PropertyAttributes.Record

/-- Each field test inspects presence as well as its proposed value.
Equality of language values here is SameValue. -/
def agrees [DecidableEq α] (field : Option α) (current : α) : Bool :=
  match field with
  | none => true
  | some proposed => decide (current = proposed)

def acceptable (r : Record) (p : Property) : Bool :=
  if p.configurable then true
  else if r.configurable == some true then false
  else if !(agrees r.enumerable p.enumerable) then false
  else match p.fields with
    | .accessor g s => !r.data && agrees r.getter g && agrees r.setter s
    | .data v w => !r.accessor && (w || (r.writable != some true && agrees r.value v))

private theorem agrees_none [DecidableEq α] (x : α) : agrees none x = true := rfl
private theorem agrees_some [DecidableEq α] (v x : α) : agrees (some v) x = decide (x = v) := rfl

private theorem agrees_bool (e : Option Bool) (b : Bool) :
    agrees e b = (b == e.getD b) := by
  cases e <;> cases b <;> simp [agrees]

private theorem is_true (c : Option Bool) : decide (c = some true) = c.getD false := by
  cases c with
  | none => rfl
  | some b => cases b <;> rfl

private theorem different (c : Option Bool) : (c != some true) = !c.getD false := by
  cases c with
  | none => rfl
  | some b => cases b <;> rfl

private theorem accessor_eq (a b : Accessor) : decide (a = b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem bool_eq (a b : Bool) : decide (a = b) = (a == b) := by cases a <;> cases b <;> rfl
private theorem keep_writable (w b : Bool) : (w || !w && b) = (w || b) := by cases w <;> rfl

theorem acceptable_eq (d : Descriptor) (p : Property) :
    (read d).acceptable p = Descriptor.allowed p (d.merge p) := by
  obtain ⟨f,e,c⟩ := d
  obtain ⟨old,en,cf⟩ := p
  cases cf
  · cases old <;> cases f with
    | data v w =>
      cases v <;> cases w <;>
        simp [acceptable,read,Descriptor.allowed,Descriptor.merge,Descriptor.applyFields,
          data,accessor,agrees_bool,agrees_none,agrees_some,
          Value.sameValue,is_true,different,bool_eq,keep_writable,Bool.and_assoc]
    | accessor g s =>
      cases g <;> cases s <;>
        simp [acceptable,read,Descriptor.allowed,Descriptor.merge,Descriptor.applyFields,
          data,accessor,agrees_bool,agrees_none,agrees_some,
          is_true,different,bool_eq,Bool.and_assoc,accessor_eq,Value.sameValue]
  · rfl

/-- No current property means creation. On a present property, returning
the original attributes and writing back equal attributes have the same
effect on the ordinary object's order and lookup function. -/
def validate (extensible : Bool) (r : Record) (current : Option Property) : Option Property :=
  match current with
  | none => if extensible then some r.complete else none
  | some p => if r.acceptable p then some (r.assign p) else none

theorem validate_eq (extensible : Bool) (d : Descriptor) (current : Option Property) :
    validate extensible (read d) current = d.validate extensible current := by
  cases current <;> simp only [validate,Descriptor.validate,acceptable_eq,assign_eq,complete_eq]

theorem equivalent_encodings (e : Bool) (a b : Descriptor) (p : Option Property)
    (same : read a = read b) : a.validate e p = b.validate e p := by
  rw [← validate_eq,← validate_eq,same]

theorem compatible (e : Bool) (d : Descriptor) (p : Property) :
    d.compatible e (some p) = (read d).acceptable p := by
  rw [Descriptor.compatible,← validate_eq,validate]
  split <;> simp_all

theorem creation (e : Bool) (d : Descriptor) : d.compatible e none = e := by
  cases e <;> rfl

end Ecma262.PropertyAttributes.Record
