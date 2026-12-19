module

public import Ecma262.Runtime.Invariants.Exotic

@[expose] public section

namespace Ecma262.Runtime.Invariants

def callable (h : Heap) (a : Accessor) : Prop :=
  ∀ o, a = some o → ∃ c, h.objects o = some c ∧ c.callable = true

def populated (h : Heap) (p : Property) : Prop :=
  match p.fields with
  | .data .. => True
  | .accessor get set => callable h get ∧ callable h set

/-- ECMA-262 Property Attributes and Property Descriptor Specification Type.
A supplied getter or setter is undefined or a function object. Omission
is also valid and does not overwrite an existing attribute. -/
def descriptorInput (h : Heap) (d : Descriptor) : Prop :=
  match d.fields with
  | .accessor g s => callable h (g.getD none) ∧ callable h (s.getD none)
  | _ => True

/-- The heap-dependent argument sorts in the essential internal methods
table. The target's own method flags are checked separately. In particular
[[Construct]] requires a constructor for newTarget. -/
def wellTyped (h : Heap) : Method α → Prop
  | .defineOwn _ d => descriptorInput h d
  | .construct _ target => ∃ c, h.objects target = some c ∧ c.constructor = true
  | _ => True

theorem callable_none (h : Heap) : callable h none := by simp [callable]

theorem callable_some (h : Heap) (o : ObjectId) :
    callable h (some o) ↔ ∃ c, h.objects o = some c ∧ c.callable = true :=
  ⟨fun f => f o rfl,by rintro f i eq;cases eq;exact f⟩

/-- An equivalent statement using only supplied fields. -/
theorem supplied (h : Heap) (a : Option Accessor) :
    callable h (a.getD none) ↔
      ∀ o, a = some (some o) → ∃ c, h.objects o = some c ∧ c.callable = true := by
  cases a <;> simp [callable]

theorem descriptor_iff (h : Heap) (k : Key) (g s : Option Accessor) (e c : Option Bool) :
    wellTyped h (.defineOwn k ⟨.accessor g s,e,c⟩) ↔
    ∀ o, g = some (some o) ∨ s = some (some o) →
      ∃ f, h.objects o = some f ∧ f.callable = true := by
  simp only [wellTyped,descriptorInput,supplied]
  exact ⟨fun ⟨a,b⟩ i either => either.elim (a i) (b i),
    fun f => ⟨fun i e => f i (.inl e),fun i e => f i (.inr e)⟩⟩

theorem construct_iff (h : Heap) (args : List Value) (t : ObjectId) :
    wellTyped h (.construct args t) ↔
      ∃ f, h.objects t = some f ∧ hasMethod f (.construct args t) = true := Iff.rfl

theorem descriptor_complete (h : Heap) (d : Descriptor) :
    descriptorInput h d ↔ populated h d.complete := by
  obtain ⟨fields,e,c⟩ := d
  rcases fields with ⟨v,w⟩|⟨v,w⟩ <;> cases v <;> cases w <;>
    simp [descriptorInput,populated,Descriptor.complete,Descriptor.merge,
      Descriptor.applyFields,callable_none]

theorem populated_merge {h : Heap} {d : Descriptor} {p : Property}
    (before : populated h p) (typed : descriptorInput h d) : populated h (d.merge p) := by
  obtain ⟨df,de,dc⟩ := d
  obtain ⟨pf,pe,pc⟩ := p
  rcases df with ⟨v,w⟩|⟨v,w⟩ <;> cases v <;> cases w <;> cases pf <;>
    simp_all [descriptorInput,populated,Descriptor.merge,Descriptor.applyFields,callable_none]

theorem populated_validate {h : Heap} {d : Descriptor} {current : Option Property}
    {extensible : Bool} {p : Property}
    (before : ∀ q, current = some q → populated h q) (typed : descriptorInput h d)
    (accepted : d.validate extensible current = some p) : populated h p := by
  cases current with
  | none =>
    simp [Descriptor.validate] at accepted
    exact accepted.2 ▸ (descriptor_complete _ _).mp typed
  | some q =>
    simp [Descriptor.validate] at accepted
    exact accepted.2 ▸ populated_merge (before q rfl) typed

end Ecma262.Runtime.Invariants
