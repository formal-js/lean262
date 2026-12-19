module

public import Ecma262.Runtime.ObjectIntegrity.Effects
public import Ecma262.Runtime.Invariants.Ordinary

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectIntegrity
open Invariants
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {level : Level} {p : Property} {k : Key} {ks : List Key} {a : Ordinary}
    {c : Cell} {o : ObjectId} {h : Heap}

/-- Configuration changes never replace getter/setter identities, values
or enumerability. Sealing alone preserves a data property's write bit. -/
def protect (level : Level) (p : Property) : Property :=
  {p with configurable := false, fields := match level,p.fields with
    | .frozen,.data value _ => .data value false
    | _,f => f}

theorem validate (ext : Bool) (level : Level) (p : Property) :
    Descriptor.validate ext (descriptor level p) (some p) = some (protect level p) := by
  rcases p with ⟨(_|⟨_,_⟩),en,cfg⟩
  case data v w =>
    cases level <;> cases cfg <;> cases w <;>
      simp [Descriptor.validate,descriptor,lock,Descriptor.merge,Descriptor.applyFields,
        Descriptor.allowed,Value.sameValue,protect]
  case accessor =>
    cases level <;> cases cfg <;>
      simp [Descriptor.validate,descriptor,lock,Descriptor.merge,Descriptor.applyFields,
        Descriptor.allowed,protect]

theorem after_protect (level : Level) (p : Property) :
    fixed level (protect level p) = true ∧ protect level (protect level p) = protect level p := by
  rcases p with ⟨f,_,_⟩
  cases level <;> cases f <;> exact ⟨rfl,rfl⟩

theorem fixed_iff : fixed level p = true ↔ protect level p = p := by
  rcases p with ⟨f,en,cfg⟩
  cases f with
  | data v w => cases cfg <;> cases w <;> cases level <;> simp [fixed,protect]
  | accessor => cases cfg <;> cases level <;> simp [fixed,protect]

/-- Change a specified subset of the existing properties. -/
def modify (level : Level) (keys : List Key) (a : Ordinary) : Ordinary where
  prototype := a.prototype
  extensible := a.extensible
  order := a.order
  uniqueKeys := a.uniqueKeys
  own k := if k ∈ keys then (a.own k).map (protect level) else a.own k
  domain := by intro j; split <;> simp [a.domain]

def result (level : Level) (a : Ordinary) :=
  modify level a.ownPropertyKeys a.preventExtensions

theorem result_own (level : Level) (a : Ordinary) (k : Key) :
    (result level a).own k = (a.own k).map (protect level) := by
  simp only [result,modify,Ordinary.preventExtensions,ordinaryKeysDomain]
  cases a.own k <;> rfl

private theorem base_ext {a b : Ordinary} (proto : a.prototype = b.prototype)
    (ext : a.extensible = b.extensible) (order : a.order = b.order)
    (own : ∀ j, a.own j = b.own j) : a = b := by
  have eq := funext own
  cases a; cases b
  simp only at proto ext order eq
  cases proto; cases ext; cases order; cases eq; rfl

theorem modify_nil (level : Level) (a : Ordinary) : modify level [] a = a := by
  apply base_ext rfl rfl rfl
  intro j; simp [modify]

theorem modify_cons (seen : a.own k = some p) (level : Level) (ks : List Key) :
    modify level ks (a.put k (protect level p)) = modify level (k::ks) a := by
  have mem := (a.domain k).mpr (by rw [seen]; rfl)
  refine base_ext ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · simp [modify,Ordinary.put,mem]
  intro j
  by_cases eq : j = k
  · subst j; simp [modify,Ordinary.put,seen,(after_protect level p).2]
  · simp [modify,Ordinary.put,eq]

def satisfies (level : Level) (a : Ordinary) : Bool :=
  !a.extensible && a.ownPropertyKeys.all fun k => (a.own k).all (fixed level)

theorem satisfies_iff :
    satisfies level a = true ↔
      a.extensible = false ∧ ∀ k p, a.own k = some p → fixed level p = true := by
  simp only [satisfies,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,ordinaryKeysDomain]
  constructor
  · rintro ⟨closed,f⟩
    refine ⟨closed,fun k p present => ?_⟩
    have ok := f k (by rw [present]; rfl)
    rw [present] at ok; exact ok
  · rintro ⟨closed,f⟩
    refine ⟨closed,fun k mem => ?_⟩
    cases present : a.own k with
    | none => rfl
    | some p => exact f k p present

theorem satisfies_result (level : Level) (a : Ordinary) :
    satisfies level (result level a) = true := by
  apply satisfies_iff.mpr
  refine ⟨rfl,?_⟩
  intro k p live
  rw [result_own] at live
  obtain ⟨q,_,rfl⟩ := Option.map_eq_some_iff.mp live
  exact (after_protect level q).1

theorem frozen_sealed (frozen : satisfies .frozen a = true) : satisfies .sealed a = true := by
  obtain ⟨closed,good⟩ := satisfies_iff.mp frozen
  refine satisfies_iff.mpr ⟨closed,?_⟩
  intro k p live
  have ok := good k p live
  cases p with
  | mk f en cfg => cases f <;> cases cfg <;> first | rfl | contradiction

theorem idempotent (held : satisfies level a = true) : result level a = a := by
  obtain ⟨closed,good⟩ := satisfies_iff.mp held
  refine base_ext ?_ ?_ ?_ ?_
  · rfl
  · exact closed.symm
  · rfl
  intro k
  rw [result_own]
  cases found : a.own k with
  | none => rfl
  | some p => exact congrArg some (fixed_iff.mp (good k p found))

/-- The runtime keeps auxiliary observations about for-in enumeration
and buffer detachment. A lock operation cannot invalidate either. -/
def replace (h : Heap) (o : ObjectId) (c : Cell) : Heap :=
  {h with objects := fun j => if j = o then some c else h.objects j}

theorem replace_same (found : h.objects o = some c) : replace h o c = h := by
  have eq : (fun j => if j = o then some c else h.objects j) = h.objects := by
    funext j; split
    · subst j; exact found.symm
    · rfl
  unfold replace; rw [eq]

theorem replace_twice (h : Heap) (o : ObjectId) (c d : Cell) :
    replace (replace h o c) o d = replace h o d := by
  have eq : (fun j => if j = o then some d else (replace h o c).objects j) =
      (fun j => if j = o then some d else h.objects j) := by
    funext j; by_cases b : j = o <;> simp [replace,b]
  unfold replace at eq
  unfold replace; rw [eq]

theorem replace_at (h : Heap) (o : ObjectId) (c : Cell) :
    (replace h o c).objects o = some c := by simp [replace]

theorem store_base (found : h.objects o = some c) (base : Ordinary)
    (stable : ∀ ancestor, Enumeration.changed ancestor c.base base = false) :
    h.set o {c with base} = replace h o {c with base} := by
  have guards : ∀ g : Enumeration.Guard, g.write o c.base base = g := by
    intro g; cases g <;> simp [Enumeration.Guard.write,stable]
  have unchanged : (fun j => if (decide (j = o) && ((h.objects j).bind Cell.buffer).any
      (fun b => !b.detached) && !(c.buffer.any (fun b => !b.detached))) then
      h.detachments j + 1 else h.detachments j) = h.detachments := by
    funext j
    by_cases ne : j = o
    · subst j
      simp [found]
    · simp [ne]
  have kept : Heap.writeGuards o (some c) base h.guards = h.guards :=
    Heap.writeGuards_unchanged o c base h.guards guards
  simp only [Heap.set,replace,found,kept,unchanged]

theorem unchanged (a : Ordinary) (level : Level) (keys : List Key) (anc : Bool) :
    Enumeration.changed anc a (modify level keys a) = false := by
  rw [← Bool.not_eq_true,Enumeration.changed_iff]
  simp only [modify,ne_eq,not_true_eq_false,false_or]
  rw [not_or]
  constructor
  · rintro ⟨k,_,bad⟩
    split at bad
    · apply bad; cases a.own k <;> rfl
    exact bad rfl
  · rintro ⟨_,k,mem,absent⟩
    simp [absent] at mem

theorem prevent_unchanged (a : Ordinary) (anc : Bool) :
    Enumeration.changed anc a a.preventExtensions = false := by
  simp [← Bool.not_eq_true,Enumeration.changed_iff,Ordinary.preventExtensions]
  rintro _ k mem eq; rw [eq] at mem; contradiction
end Ecma262.Runtime.ObjectIntegrity
