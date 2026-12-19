module

public import Ecma262.Properties

@[expose] public section

namespace Ecma262.PropertyAttributes

/-- The six named fields of a descriptor. A missing getter is distinct
from a present getter whose value is undefined. -/
structure Record where
  value : Option Value := none
  writable : Option Bool := none
  getter : Option Accessor := none
  setter : Option Accessor := none
  enumerable : Option Bool := none
  configurable : Option Bool := none
  deriving DecidableEq

namespace Record

def data (r : Record) : Bool := r.value.isSome || r.writable.isSome
def accessor (r : Record) : Bool := r.getter.isSome || r.setter.isSome
def valid (r : Record) : Prop := ¬ (r.data = true ∧ r.accessor = true)
def generic (r : Record) : Bool := !r.data && !r.accessor

def read (d : Descriptor) : Record :=
  match d.fields with
  | .data v w => ⟨v,w,none,none,d.enumerable,d.configurable⟩
  | .accessor g s => ⟨none,none,g,s,d.enumerable,d.configurable⟩

def write (r : Record) : Descriptor :=
  ⟨if r.accessor then .accessor r.getter r.setter else .data r.value r.writable,
    r.enumerable,r.configurable⟩

theorem classes (d : Descriptor) :
    (read d).data = Descriptor.isData (some d) ∧
    (read d).accessor = Descriptor.isAccessor (some d) ∧
    (read d).generic = Descriptor.isGeneric (some d) := by
  obtain ⟨f,e,c⟩ := d
  cases f <;> simp [data,accessor,generic,read,Descriptor.isGeneric,Descriptor.isAccessor,Descriptor.isData]

theorem validity (d : Descriptor) : (read d).valid := by
  obtain ⟨f,e,c⟩ := d
  cases f <;> simp [valid,read,data,accessor]

theorem representable (r : Record) : (∃ d, read d = r) ↔ r.valid := by
  constructor
  · rintro ⟨d,rfl⟩
    exact validity d
  · intro h
    refine ⟨r.write,?_⟩
    obtain ⟨v,w,g,s,e,c⟩ := r
    cases v <;> cases w <;> cases g <;> cases s <;> first
      | rfl
      | exact False.elim (h ⟨rfl,rfl⟩)

/-- The data and accessor encodings of an empty change list are
identical as records, including both shared attributes. -/
theorem normalize (d : Descriptor) :
    (read d).write = match d.fields with
    | .accessor none none => {d with fields := .data none none}
    | _ => d := by
  obtain ⟨f,e,c⟩ := d
  cases f with
  | data => rfl
  | accessor g s => cases g <;> cases s <;> rfl

/-- Defaults of Table “Attributes of an Object property”. -/
def complete (r : Record) : Property :=
  ⟨if r.accessor then .accessor (r.getter.getD none) (r.setter.getD none)
    else .data (r.value.getD .undefined) (r.writable.getD false),
    r.enumerable.getD false,r.configurable.getD false⟩

theorem complete_eq (d : Descriptor) : (read d).complete = d.complete := by
  obtain ⟨f,e,c⟩ := d
  cases f with
  | data v w => cases v <;> cases w <;> rfl
  | accessor g s => cases g <;> cases s <;> rfl

/-- Keep all omitted fields on an update. On conversion between kinds,
only Enumerable and Configurable come from the old property. -/
def assign (r : Record) (p : Property) : Property :=
  let fields := match p.fields with
    | .data v w =>
      if r.accessor then r.complete.fields else .data (r.value.getD v) (r.writable.getD w)
    | .accessor g s =>
      if r.data then r.complete.fields else .accessor (r.getter.getD g) (r.setter.getD s)
  ⟨fields,r.enumerable.getD p.enumerable,r.configurable.getD p.configurable⟩

theorem assign_eq (d : Descriptor) (p : Property) : (read d).assign p = d.merge p := by
  obtain ⟨f,e,c⟩ := d
  obtain ⟨old,_,_⟩ := p
  cases old <;> cases f with
  | data v w => cases v <;> cases w <;> rfl
  | accessor g s => cases g <;> cases s <;> rfl

end Record
end Ecma262.PropertyAttributes
