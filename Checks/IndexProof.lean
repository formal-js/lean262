import Ecma262.IndexProof

namespace Checks.IndexProof
open Ecma262 Ecma262.Index Ecma262.NumericText Ecma262.Runtime

set_option exponentiation.threshold 2200
set_option maxRecDepth 4096

theorem positive_zero (choice : Choice) :
    IntegerIndex choice (key "0") 0 ∧ ArrayIndex choice (key "0") 0 ∧
    Canonical choice (lit "0") (some .zero) :=
  ⟨(integer_iff _ _ _).mpr ⟨⟨_,rfl,by decide +kernel⟩,by decide⟩,
    (fast_path _ _ _).mp (by decide +kernel),
    (canonical_digits choice (i := 0) (by decide +kernel) (by decide) _).mpr rfl⟩

theorem negative_zero (choice : Choice) (i : Nat) :
    Canonical choice (lit "-0") (some .negZero) ∧
    ¬ IntegerIndex choice (key "-0") i ∧ ¬ ArrayIndex choice (key "-0") i := by
  have no : ¬ IntegerIndex choice (key "-0") i := by
    intro ok
    obtain ⟨⟨s,eq,text⟩,_⟩ := (integer_iff _ _ _).mp ok
    cases eq
    exact digits_not_minus i text.symm
  exact ⟨rfl,no,fun h => no h.1⟩

theorem array_end (choice : Choice) :
    ArrayIndex choice (key "4294967294") (2^32-2) ∧
    IntegerIndex choice (key "4294967295") (2^32-1) ∧
    ¬ ∃ i, ArrayIndex choice (key "4294967295") i := by
  refine ⟨(fast_path _ _ _).mp (by decide +kernel),(integer_iff _ _ _).mpr ⟨⟨_,rfl,by decide +kernel⟩,by decide⟩,?_⟩
  rintro ⟨i,ok⟩
  have no : Ordinary.arrayIndex (key "4294967295") = none := rfl
  rw [(fast_path _ _ _).mpr ok] at no
  contradiction

theorem integer_end (choice : Choice) :
    IntegerIndex choice (key "9007199254740991") (2^53-1) ∧
    ¬ ∃ i, IntegerIndex choice (key "9007199254740992") i := by
  refine ⟨(integer_iff _ _ _).mpr ⟨⟨_,rfl,by decide +kernel⟩,by decide⟩,?_⟩
  rintro ⟨i,ok⟩
  obtain ⟨⟨s,eq,text⟩,bound⟩ := (integer_iff _ _ _).mp ok
  cases eq
  have over : digits decimal (2^53) = digits decimal i := by
    rw [← text]; decide +kernel
  have same : 2^53 = i := by rw [← fold_digits (2^53),over,fold_digits]
  omega

theorem alternate_spellings (choice : Choice) (i : Nat) :
    ¬ ArrayIndex choice (key "00") i ∧ ¬ ArrayIndex choice (key "+1") i ∧
    ¬ ArrayIndex choice (key "1e0") i ∧ ¬ ArrayIndex choice (key "0.0") i ∧
    ¬ ArrayIndex choice (key " 1") i := by
  have skip {k : Key} (no : Ordinary.arrayIndex k = none) : ¬ ArrayIndex choice k i := by
    rw [← fast_path,no]; simp
  exact ⟨skip (by decide +kernel),skip (by decide +kernel),skip (by decide +kernel),skip (by decide +kernel),skip (by decide +kernel)⟩

theorem typed_max_safe (r : Realm) (δ : Dispatch) (h h' : Heap)
    (answer : Runs δ h (typedArrayKey r (key "9007199254740991")) h' (.ok a)) :
    a.any integerIndex = true :=
  (typed_key_iff r δ h _ answer).mpr ⟨_,(integer_end r.options.roundUp).1⟩

theorem symbols (choice : Choice) (sym : SymbolId) (i : Nat) :
    ¬ IntegerIndex choice (.sym sym) i ∧ ¬ ArrayIndex choice (.sym sym) i := by
  simp [IntegerIndex,ArrayIndex]

theorem last_array_u32 (cfg : RealmOptions) :
    toUint32 cfg (.string (lit "4294967294")) = .done (Number.ofInt (2^32-2)) ∧
    Number.toUint32 (Number.ofInt (2^32-2)) = 2^32-2 :=
  array_conversion cfg (i := 2^32-2) (by decide +kernel)

end Checks.IndexProof
