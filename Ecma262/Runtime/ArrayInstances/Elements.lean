module

public import Ecma262.Runtime.ArrayInstances.Resize

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayInstances
open Invariants

def NoValue (d : Descriptor) := ∀ v w, d.fields ≠ .data (some v) w

def requested (d : Descriptor) (x : Bool) : Bool :=
  match d.fields with
  | .data _ w => w.getD x
  | .accessor .. => x

def permitted (d : Descriptor) (x : Bool) : Bool :=
  !(Descriptor.isAccessor (some d)) && (x || !requested d x) &&
    !(d.enumerable.getD false) && !(d.configurable.getD false)

private theorem no_value_validate (ext x : Bool) (v : Value) (no : NoValue d) :
    d.validate ext (some ⟨.data v x,false,false⟩) =
      if permitted d x then some ⟨.data v (requested d x),false,false⟩ else none := by
  obtain ⟨f,e,c⟩ := d
  cases f with
  | data value w =>
    cases value
    · cases w <;>
        simp [Descriptor.validate,Descriptor.allowed,
          permitted,requested,Descriptor.isAccessor,Descriptor.merge,Descriptor.applyFields,
          Value.sameValue]
      all_goals split <;> split <;> grind
    · exact False.elim (no _ _ rfl)
  | accessor g s =>
    cases g <;> cases s <;>
      simp [Descriptor.validate,Descriptor.allowed,
        permitted,requested,Descriptor.isAccessor,Descriptor.merge,Descriptor.applyFields,
        Value.sameValue]
    all_goals split <;> split <;> grind

theorem no_value {a : Ordinary} (h : Shape a n x) (no : NoValue d) :
    a.defineOwnProperty lengthKey d =
      if permitted d x then (true,a.put lengthKey (lengthProp n (requested d x)))
      else (false,a) := by
  unfold Ordinary.defineOwnProperty
  rw [h.length,lengthProp,no_value_validate _ x _ no]
  cases permitted d x <;> rfl

theorem Shape.only_length {a : Ordinary} (h : Shape a n x) (w : Bool) :
    Shape (a.put lengthKey (lengthProp n w)) n w := by
  refine ⟨h.bound,by simp [Ordinary.put],?_⟩
  intro k i idx present
  exact h.elements _ _ idx (by simpa [Ordinary.put,not_length idx] using present)

theorem Shape.nonindex {a : Ordinary} (h : Shape a n x)
    (ne : k ≠ lengthKey) (other : Ordinary.arrayIndex k = none) (d : Descriptor) :
    Shape (a.defineOwnProperty k d).2 n x := by
  refine ⟨h.bound,(a.define_local _ _ _ ne.symm).trans h.length,?_⟩
  intro j i idx present
  have diff : j ≠ k := by rintro rfl; rw [other] at idx; contradiction
  rw [Ordinary.define_local _ _ _ _ diff] at present
  exact h.elements _ _ idx present

def afterIndex (a : Ordinary) (n i : Nat) :=
  if i < n then a else (a.defineOwnProperty lengthKey (lengthChange {} (i+1) none)).2

/-- When an indexed definition succeeds, only its key and the length can
change. It may freely create a non-enumerable element or an accessor. -/
structure Defined (a b : Ordinary) (n : Nat) (x : Bool) (k : Key) (i : Nat) (p : Property) : Prop where
  shape : Shape b (max n (i+1)) x
  element : b.own k = some p
  kept : ∀ j, j ≠ k → j ≠ lengthKey → b.own j = a.own j
  proto : b.prototype = a.prototype
  extensible : b.extensible = a.extensible
  preserves : Preserves a b

theorem define_element {a : Ordinary} (initial : Shape a n x)
    (idx : Ordinary.arrayIndex k = some i) (can : ¬ (i ≥ n ∧ x = false))
    (valid : Descriptor.validate a.extensible d (a.own k) = some p) :
    Defined a (afterIndex (a.put k p) n i) n x k i p := by
  have pr := preserves_define a k d
  simp only [Ordinary.defineOwnProperty,valid] at pr
  have ne := not_length idx
  have len : (a.put k p).own lengthKey = some (lengthProp n x) := by
    simp [Ordinary.put,ne.symm,initial.length]
  have below : ∀ j u, Ordinary.arrayIndex j = some u → (a.put k p).own j ≠ none →
      u < max n (i+1) := by
    intro j u index present
    by_cases eq : j = k
    · subst j; rw [idx] at index; cases index; omega
    · have small := initial.elements _ _ index (by simpa [Ordinary.put,eq] using present)
      omega
  unfold afterIndex
  split
  next lt =>
    have eq : max n (i+1) = n := by omega
    refine ⟨?_,by simp [Ordinary.put],by intro j diff _; simp [Ordinary.put,diff],rfl,rfl,pr⟩
    rw [eq] at below ⊢
    exact ⟨initial.bound,len,below⟩
  next ge =>
    have wr : x = true := by cases x <;> simp_all
    subst x
    have eq : max n (i+1) = i+1 := by omega
    have update := define_length len {} (i+1) none ⟨rfl,rfl⟩
    have pr' := preserves_define (a.put k p) lengthKey (lengthChange {} (i+1) none)
    rw [update] at pr'
    rw [update]
    refine ⟨?_,by simp [Ordinary.put,ne],?_,rfl,rfl,pr.trans pr'⟩
    · rw [eq] at below ⊢
      refine ⟨index_bound idx,by simp [Ordinary.put],?_⟩
      intro j u index present
      apply below _ _ index
      simpa [Ordinary.put,not_length index] using present
    · intro j diff other; simp [Ordinary.put,diff,other]

end Ecma262.Runtime.ArrayInstances
