module

public import Ecma262.ValueDomain.Cardinality

@[expose] public section

namespace Ecma262.ValueDomain

/-- The eight disjoint language types and their carriers. The two
singleton types share a carrier but have different tags. -/
def carrier : Kind → Type
  | .undefined | .null => Unit
  | .boolean => Bool
  | .string => JSString
  | .symbol => SymbolId
  | .number => Number
  | .bigint => Int
  | .object => ObjectId

def construct : (k : Kind) → carrier k → Value
  | .undefined, _ => .undefined
  | .null, _ => .null
  | .boolean, b => .boolean b
  | .string, s => .string s
  | .symbol, s => .symbol s
  | .number, n => .number n
  | .bigint, i => .bigint i
  | .object, o => .object o

def components : Value → (Σ k : Kind, carrier k)
  | .undefined => ⟨.undefined,()⟩
  | .null => ⟨.null,()⟩
  | .boolean b => ⟨.boolean,b⟩
  | .string s => ⟨.string,s⟩
  | .symbol s => ⟨.symbol,s⟩
  | .number n => ⟨.number,n⟩
  | .bigint i => ⟨.bigint,i⟩
  | .object o => ⟨.object,o⟩

theorem components_construct (k : Kind) (x : carrier k) :
    components (construct k x) = ⟨k,x⟩ := by cases k <;> rfl

theorem construct_components (v : Value) :
    construct (components v).1 (components v).2 = v := by cases v <;> rfl

theorem kind_construct (k : Kind) (x : carrier k) : (construct k x).kind = k := by
  cases k <;> rfl

theorem disjoint {k j : Kind} (h : k ≠ j) (x : carrier k) (y : carrier j) :
    construct k x ≠ construct j y := by
  intro e
  exact h ((kind_construct k x).symm.trans ((congrArg Value.kind e).trans (kind_construct j y)))

theorem exhaustive (v : Value) (k : Kind) :
    v.kind = k ↔ ∃ x : carrier k, construct k x = v := by
  constructor
  · rintro rfl
    rw [show v.kind = (components v).1 by cases v <;> rfl]
    exact ⟨(components v).2,construct_components v⟩
  rintro ⟨x,rfl⟩
  exact kind_construct _ _

theorem primitive_iff (v : Value) : (∃ p : Primitive, p.val = v) ↔
    v = .undefined ∨ v = .null ∨ (∃ b, v = .boolean b) ∨ (∃ s, v = .string s) ∨
    (∃ s, v = .symbol s) ∨ (∃ n, v = .number n) ∨ (∃ z, v = .bigint z) := by
  cases v <;> simp [Primitive,Value.kind]

theorem numeric_iff (v : Value) :
    (∃ a, value a = v) ↔ v.kind = .number ∨ v.kind = .bigint := by
  constructor
  · rintro ⟨a,rfl⟩; cases a <;> simp [value,Value.kind]
  rw [exhaustive,exhaustive]
  rintro (⟨n,rfl⟩|⟨z,rfl⟩)
  · exact ⟨.number n,rfl⟩
  · exact ⟨.bigint z,rfl⟩

theorem numeric_injective (a b : Numeric) : value a = value b ↔ a = b := by
  cases a <;> cases b <;> simp [value]

theorem undefined_iff (v : Value) : v.kind = .undefined ↔ v = .undefined := by
  cases v <;> simp [Value.kind]

theorem null_iff (v : Value) : v.kind = .null ↔ v = .null := by
  cases v <;> simp [Value.kind]

theorem boolean_iff (v : Value) :
    v.kind = .boolean ↔ v = .boolean true ∨ v = .boolean false := by
  cases v <;> simp [Value.kind]

def singleton (k : Kind) (v : Value) (unique : ∀ x : Value, x.kind = k ↔ x = v) :
    Cardinality {x : Value // x.kind = k} 1 where
  encode _ := 0
  decode _ := ⟨v, (unique v).mpr rfl⟩
  left x := Subtype.ext ((unique _).mp x.property).symm
  right i := Fin.ext (by simp)

def undefinedCount := singleton .undefined .undefined undefined_iff
def nullCount := singleton .null .null null_iff

def booleanCount : Cardinality {x : Value // x.kind = .boolean} 2 where
  encode x := if x.val = .boolean false then 0 else 1
  decode i := ⟨.boolean (decide (i.val = 1)),rfl⟩
  left x := by
    apply Subtype.ext
    dsimp only
    rcases (boolean_iff _).mp x.property with e|e <;> rw [e] <;> rfl
  right i := by
    have vals : i = 0 ∨ i = 1 := by omega
    rcases vals with rfl|rfl <;> rfl

/-- No well-formedness or normalization condition is imposed on a string.
The unit type is Fin 65536, and the length bound alone is necessary
and sufficient for every list of those units. -/
theorem string_iff (units : Units) :
    (∃ s : JSString, s.val = units) ↔ units.length ≤ 2^53-1 := by
  constructor
  · rintro ⟨s,rfl⟩; have := s.property; omega
  exact fun h => ⟨⟨units,by omega⟩,rfl⟩

theorem string_equality (s t : JSString) : Value.sameValue (.string s) (.string t) = true ↔
    s.val.length = t.val.length ∧
    ∀ (i : Nat) (hs : i < s.val.length) (ht : i < t.val.length), s.val[i] = t.val[i] := by
  simp only [Value.sameValue,decide_eq_true_eq,Value.string.injEq]
  constructor
  · rintro rfl; exact ⟨rfl,fun _ _ _ => rfl⟩
  exact fun h => Subtype.ext (List.ext_getElem h.1 h.2)

theorem sameValue (x y : Value) : x.sameValue y = true ↔ x = y := by
  simp [Value.sameValue]

theorem sameType (x y : Value) :
    x.sameType y = true ↔ ∃ k, (∃ a : carrier k, construct k a = x) ∧
      (∃ b : carrier k, construct k b = y) := by
  simp only [Value.sameType,decide_eq_true_eq,← exhaustive]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => h.trans e.symm⟩

def signedZero (x : Value) := x = .number .zero ∨ x = .number .negZero

theorem canonical_cases (x : Value) :
    (signedZero x ∧ x.canonicalizeKeyedCollectionKey = .number .zero) ∨
      (¬signedZero x ∧ x.canonicalizeKeyedCollectionKey = x) := by
  cases x with
  | number n =>
    cases n with
    | finite s m =>
      by_cases h : m = 0
      · subst m; cases s <;> simp [signedZero,Number.zero,Number.negZero] <;> rfl
      simp [signedZero,Value.canonicalizeKeyedCollectionKey, Number.canonical,Number.zero,
            Number.negZero,Number.isZero,h]
    | _ => simp [signedZero,Number.zero,Number.negZero]; rfl
  | _ => simp [signedZero,Value.canonicalizeKeyedCollectionKey]

theorem sameValueZero (x y : Value) :
    x.sameValueZero y = true ↔ x = y ∨ (signedZero x ∧ signedZero y) := by
  rw [Value.key_equivalence]
  rcases canonical_cases x with ⟨p,e⟩ | ⟨p,e⟩ <;> rcases canonical_cases y with ⟨q,f⟩ | ⟨q,f⟩
  · simp [p,q,e,f]
  · rw [e,f]; constructor
    · rintro rfl; exact False.elim (q (.inl rfl))
    · rintro (rfl|⟨_,h⟩) <;> contradiction
  · rw [e,f]; constructor
    · rintro rfl; exact False.elim (p (.inl rfl))
    · rintro (rfl|⟨h,_⟩) <;> contradiction
  simp [p,e,f]

theorem strict (x y : Value) :
    x.isStrictlyEqual y = true ↔
      x ≠ .number .nan ∧ y ≠ .number .nan ∧ x.sameValueZero y = true := by
  cases x <;> cases y <;>
    simp [Value.isStrictlyEqual,Value.sameValueZero,Value.sameValue,Value.canonicalizeKeyedCollectionKey]
  rename_i n m
  have notNaN (a : Number) : a.isNaN = false ↔ a ≠ .nan := by cases a <;> simp [Number.isNaN]
  simp [Number.equal,Number.sameValueZero,Number.sameValue,notNaN,and_assoc]

theorem sameValueZero_equivalence : Equivalence (fun x y : Value => x.sameValueZero y = true) := by
  constructor
  · intro x; exact (Value.key_equivalence x x).mpr rfl
  · intro x y h; exact (Value.key_equivalence _ _).mpr ((Value.key_equivalence _ _).mp h).symm
  · intro x y z h g
    exact (Value.key_equivalence _ _).mpr
      (((Value.key_equivalence _ _).mp h).trans ((Value.key_equivalence _ _).mp g))

theorem strict_equivalence : Equivalence
    (fun x y : {v : Value // v ≠ .number .nan} => x.val.isStrictlyEqual y.val = true) := by
  constructor
  · intro x
    exact (strict _ _).mpr ⟨x.property,x.property,sameValueZero_equivalence.refl _⟩
  · intro x y h
    exact (strict _ _).mpr ⟨y.property,x.property,
      sameValueZero_equivalence.symm ((strict _ _).mp h).2.2⟩
  intro x y z h g
  exact (strict _ _).mpr ⟨x.property,z.property,
    sameValueZero_equivalence.trans ((strict _ _).mp h).2.2 ((strict _ _).mp g).2.2⟩

end Ecma262.ValueDomain
