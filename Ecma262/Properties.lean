module

public import Ecma262.Values

@[expose] public section

namespace Ecma262
/-- An accessor is undefined or the identity of a callable object. Callability
is a heap invariant. A missing field is separate from an undefined accessor. -/
abbrev Accessor := Option ObjectId
inductive Fields where
  | data (value : Value) (writable : Bool)
  | accessor (getter setter : Accessor)
  deriving DecidableEq

structure Property where
  fields : Fields
  enumerable : Bool
  configurable : Bool
  deriving DecidableEq

inductive Changes where
  | data (value : Option Value) (writable : Option Bool)
  | accessor (getter setter : Option Accessor)
  deriving DecidableEq

structure Descriptor where
  fields : Changes := .data none none
  enumerable : Option Bool := none
  configurable : Option Bool := none
  deriving DecidableEq

namespace Descriptor
def isAccessor : Option Descriptor → Bool
  | some ⟨.accessor g s, _, _⟩ => g.isSome || s.isSome
  | _ => false
def isData : Option Descriptor → Bool
  | some ⟨.data v w, _, _⟩ => v.isSome || w.isSome
  | _ => false
def isGeneric (d : Option Descriptor) := d.isSome && !isAccessor d && !isData d

def applyFields : Changes → Fields → Fields
  | .data none none, f | .accessor none none, f => f
  | .data v w, .data v₀ w₀ => .data (v.getD v₀) (w.getD w₀)
  | .data v w, .accessor .. => .data (v.getD .undefined) (w.getD false)
  | .accessor g s, .accessor g₀ s₀ => .accessor (g.getD g₀) (s.getD s₀)
  | .accessor g s, .data .. => .accessor (g.getD none) (s.getD none)

def merge (d : Descriptor) (p : Property) : Property :=
  ⟨applyFields d.fields p.fields, d.enumerable.getD p.enumerable,
   d.configurable.getD p.configurable⟩

def complete (d : Descriptor) := d.merge ⟨.data .undefined false, false, false⟩

/-- Check the resulting attributes against the current non-configurable
property. Value equality here is SameValue, including NaN and both zeros. -/
def allowed (p q : Property) : Bool :=
  p.configurable || (!q.configurable && p.enumerable == q.enumerable &&
    match p.fields, q.fields with
    | .data v w, .data v' w' => w || (!w' && Value.sameValue v v')
    | .accessor g s, .accessor g' s' => g == g' && s == s'
    | _, _ => false)

def validate (extensible : Bool) (d : Descriptor) (current : Option Property) :
    Option Property :=
  match current with
  | none => if extensible then some d.complete else none
  | some p => if allowed p (d.merge p) then some (d.merge p) else none

def compatible (extensible : Bool) (d : Descriptor) (current : Option Property) :=
  (validate extensible d current).isSome

theorem accepted (e : Bool) (d : Descriptor) (p q : Property)
    (h : validate e d (some p) = some q) : allowed p q := by
  simp only [validate] at h
  split at h
  · cases h; assumption
  · contradiction

theorem frozen_data (e : Bool) (d : Descriptor) (v : Value) (enum : Bool) (q : Property)
    (h : validate e d (some ⟨.data v false, enum, false⟩) = some q) :
    q = ⟨.data v false, enum, false⟩ := by
  have a := accepted _ _ _ _ h
  obtain ⟨f, en, cfg⟩ := q
  cases f <;> simp [allowed, Value.sameValue] at a
  rcases a with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  rfl

theorem frozen_accessor (e : Bool) (d : Descriptor) (g s : Accessor) (enum : Bool) (q : Property)
    (h : validate e d (some ⟨.accessor g s, enum, false⟩) = some q) :
    q = ⟨.accessor g s, enum, false⟩ := by
  have a := accepted _ _ _ _ h
  obtain ⟨f, en, cfg⟩ := q
  cases f <;> simp [allowed] at a
  rcases a with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  rfl
end Descriptor

structure Ordinary where
  prototype : Option ObjectId
  extensible : Bool
  order : List Key
  uniqueKeys : order.Nodup
  own : Key → Option Property
  domain : ∀ k, k ∈ order ↔ (own k).isSome = true

namespace Ordinary
def create (proto : Option ObjectId) : Ordinary :=
  ⟨proto, true, [], by simp, fun _ => none, by simp⟩

def preventExtensions (o : Ordinary) := { o with extensible := false }

def put (o : Ordinary) (k : Key) (p : Property) : Ordinary where
  prototype := o.prototype
  extensible := o.extensible
  order := if k ∈ o.order then o.order else o.order ++ [k]
  uniqueKeys := by
    split
    · exact o.uniqueKeys
    · simp [List.nodup_append, o.uniqueKeys]
      intro j h he; subst j; contradiction
  own := fun j => if j = k then some p else o.own j
  domain := by
    intro j
    by_cases eq : j = k
    · subst j; split <;> simp_all
    · split <;> simp [eq, o.domain]

/-- The same update, testing whether the key is new with the lookup function
instead of scanning the key order. `domain` makes the two tests agree. The
lookup is usually an indexed table, so this avoids a linear key scan. -/
def putIndexed (o : Ordinary) (k : Key) (p : Property) : Ordinary where
  prototype := o.prototype
  extensible := o.extensible
  order := if (o.own k).isSome then o.order else o.order ++ [k]
  uniqueKeys := by
    split
    · exact o.uniqueKeys
    · rename_i fresh
      simp [List.nodup_append, o.uniqueKeys]
      intro j h he; subst j; exact fresh ((o.domain _).mp h)
  own := fun j => if j = k then some p else o.own j
  domain := by
    intro j
    by_cases eq : j = k
    · subst j; split <;> simp_all [o.domain]
    · split <;> simp [eq, o.domain]

@[csimp] theorem put_eq : @put = @putIndexed := by
  funext o k p
  by_cases mem : k ∈ o.order
  · have known : (o.own k).isSome = true := (o.domain k).mp mem
    simp [put, putIndexed, mem, known]
  · have unknown : (o.own k).isSome = false := by
      cases e : (o.own k).isSome
      · rfl
      · exact absurd ((o.domain k).mpr e) mem
    simp [put, putIndexed, mem, unknown]

def defineOwnProperty (o : Ordinary) (k : Key) (d : Descriptor) : Bool × Ordinary :=
  match d.validate o.extensible (o.own k) with
  | none => (false, o)
  | some p => (true, o.put k p)

def remove (o : Ordinary) (k : Key) : Ordinary where
  prototype := o.prototype
  extensible := o.extensible
  order := o.order.filter (· != k)
  uniqueKeys := o.uniqueKeys.filter _
  own := fun j => if j = k then none else o.own j
  domain := by
    intro j; by_cases h : j = k <;> simp [h, o.domain]

def delete (o : Ordinary) (k : Key) : Bool × Ordinary :=
  match o.own k with
  | none => (true, o)
  | some p => if p.configurable then (true, o.remove k) else (false, o)

def arrayIndex : Key → Option Nat
  | .sym _ => none
  | .str s =>
    let n := s.val.foldl (fun a u => a * 10 + (u.val - 48)) 0
    if n < 4294967295 ∧ s.val = digits decimal n then some n else none

def ownPropertyKeys (o : Ordinary) : List Key :=
  let indexed := o.order.filterMap fun k => (arrayIndex k).map fun i => (i,k)
  let other := o.order.filter fun k => match k with
    | .str _ => (arrayIndex k).isNone
    | _ => false
  let syms := o.order.filter fun k => match k with | .sym _ => true | _ => false
  (indexed.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.snd ++ other ++ syms

/-- Without array index keys, no sorting takes place. The keys are the
string keys followed by the symbols, each in insertion order. -/
theorem ownPropertyKeys_of_no_index (o : Ordinary)
    (none : (o.order.filterMap fun k => (arrayIndex k).map fun i => (i,k)) = []) :
    o.ownPropertyKeys =
      o.order.filter (fun k => match k with | .str _ => (arrayIndex k).isNone | _ => false) ++
        o.order.filter (fun k => match k with | .sym _ => true | _ => false) := by
  simp only [ownPropertyKeys,none,List.mergeSort_nil,List.map_nil,List.nil_append]

theorem define_local (o : Ordinary) (k j : Key) (d : Descriptor) (h : j ≠ k) :
    (o.defineOwnProperty k d).2.own j = o.own j := by
  unfold defineOwnProperty; split <;> simp [put, h]

theorem sealed_no_new_key (o : Ordinary) (k : Key) (d : Descriptor) (h : o.own k = none) :
    o.preventExtensions.defineOwnProperty k d = (false, o.preventExtensions) := by
  simp [defineOwnProperty, preventExtensions, Descriptor.validate, h]
end Ordinary
end Ecma262
