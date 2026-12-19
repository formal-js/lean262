module

public import Ecma262.StringNumericAudit.NegativeZero
public import Ecma262.Conversion

@[expose] public section

namespace Ecma262.StringNumericAudit
open Grammar Grammar.StringNumeric NumericText

variable {s : JSString} {n : Choice → Number} {z : Option Int} {x : Number} {i : Int}

/-- Every generated parse recovers the exact UTF-16 span of the String,
with no decoding loss, and agrees with one spelling for *all* choices. -/
theorem number_provenance (p : RuntimeParse .StringNumericLiteral s) :
    ∃ n z, Trace .number (root p) n z ∧ Spelling (s.val.map Fin.val) n z ∧
      (root p).text = s.val.map Fin.val ∧
      ∀ choice, stringNumericValue choice (root p) = some (n choice) := by
  obtain ⟨_,_,t⟩ := trace (k := .number) p
  have h := t.units (k := .number) (p := p)
  refine ⟨_,_,t,h,?_,fun choice => ?_⟩
  · have valid : Allowed (root p).text := t.spelling.allowed
    rw [(root_observed p).2] at valid ⊢
    exact (code_units _ valid).symm
  · rw [(number_sound choice p).1,(h.values.1 choice).1]

theorem integer_provenance (p : RuntimeParse .StringIntegerLiteral s) :
    ∃ n i, Trace .bigint (root p) n (some i) ∧ Spelling (s.val.map Fin.val) n (some i) ∧
      (root p).text = s.val.map Fin.val ∧ stringIntegerMV (root p) = some i := by
  obtain ⟨_,z,t⟩ := trace (k := .bigint) p
  cases z with
  | none => exact (t.integer rfl).elim
  | some _ =>
    have h := t.units (k := .bigint) (p := p)
    refine ⟨_,_,t,h,?_,?_⟩
    · have valid : Allowed (root p).text := t.spelling.allowed
      rw [(root_observed p).2] at valid ⊢
      exact (code_units _ valid).symm
    · obtain ⟨_,mv,scan⟩ := bigint_sound p
      exact mv.trans (scan.symm.trans h.values.2)

theorem Spelling.unique (p : Spelling (s.val.map Fin.val) n z)
    (q : Spelling (s.val.map Fin.val) n' z') : n = n' ∧ z = z' :=
  ⟨funext fun choice => (p.values.1 choice).1.symm.trans (q.values.1 choice).1,
    p.values.2.symm.trans q.values.2⟩

/-- The Number conversion is total on String, including parse errors. -/
theorem number_conversion (cfg : RealmOptions) (s : JSString) (x : Number) :
    toNumber cfg (.string s) = .done x ↔
      (x = .nan ∧ ¬ Nonempty (RuntimeParse .StringNumericLiteral s)) ∨
      (∃ n z, Spelling (s.val.map Fin.val) n z ∧ x = n cfg.roundUp) := by
  change Eval.done (stringToNumber cfg.roundUp s) = .done x ↔ _
  rw [Eval.done.injEq,← number_iff]
  constructor
  · intro h
    cases h with
    | syntaxError bad => exact .inl ⟨rfl,bad⟩
    | parsed p mv =>
      obtain ⟨_,_,_,form,_,value⟩ := number_provenance p
      exact .inr ⟨_,_,form,Option.some.inj (mv.symm.trans (value cfg.roundUp))⟩
  · rintro (⟨rfl,bad⟩|⟨_,_,form,rfl⟩)
    · exact .syntaxError bad
    · exact (number_iff ..).mpr (form.values.1 _).1

theorem number_failure (cfg : RealmOptions) (s : JSString) :
    toNumber cfg (.string s) = .done .nan ↔
    ¬ Nonempty (RuntimeParse .StringNumericLiteral s) := by
  change Eval.done (stringToNumber cfg.roundUp s) = .done .nan ↔ _
  rw [Eval.done.injEq,number_failure_iff]

theorem negative_zero (cfg : RealmOptions) (s : JSString) :
    toNumber cfg (.string s) = .done .negZero ↔ NegativeZero cfg.roundUp (s.val.map Fin.val) := by
  change Eval.done (stringToNumber cfg.roundUp s) = .done .negZero ↔ _
  rw [Eval.done.injEq,negative_iff]

theorem bigint_conversion (cfg : RealmOptions) (s : JSString) (i : Int) :
    toBigInt cfg (.string s) = .done i ↔
    ∃ n, Spelling (s.val.map Fin.val) n (some i) := by
  have eq : toBigInt cfg (.string s) = .done i ↔ stringToBigInt s = some i := by
    change (match stringToBigInt s with
      | none => Eval.raise .syntaxError
      | some j => Eval.done j) = .done i ↔ _
    cases stringToBigInt s <;> simp
  rw [eq]
  constructor
  · intro success
    obtain ⟨p⟩ := bigint_complete _ success
    obtain ⟨_,_,_,form,_⟩ := integer_provenance p
    cases Option.some.inj (success.symm.trans form.values.2)
    exact ⟨_,form⟩
  · rintro ⟨_,form⟩
    exact form.values.2

theorem bigint_failure (cfg : RealmOptions) (s : JSString) :
    toBigInt cfg (.string s) = .raise .syntaxError ↔
    ¬ Nonempty (RuntimeParse .StringIntegerLiteral s) := by
  rw [← bigint_failure_iff]
  change (match stringToBigInt s with
      | none => Eval.raise .syntaxError
      | some j => Eval.done j) = .raise .syntaxError ↔ _
  cases stringToBigInt s <;> simp

/-- A single raw spelling supplies derivations for the two grammar goals
and fixes both actual conversions. No choices made for Number affect BigInt. -/
theorem Spelling.conversions (p : Spelling (s.val.map Fin.val) n z) (cfg : RealmOptions) :
    Nonempty (RuntimeParse .StringNumericLiteral s) ∧
    toNumber cfg (.string s) = .done (n cfg.roundUp) ∧
    (Nonempty (RuntimeParse .StringIntegerLiteral s) ↔ z ≠ none) ∧
    toBigInt cfg (.string s) = (match z with
      | some i => .done i
      | none => .raise .syntaxError) := by
  have iffInt : Nonempty (RuntimeParse .StringIntegerLiteral s) ↔ z ≠ none := by
    rw [← p.values.2,ne_eq,bigint_failure_iff]
    exact ⟨not_not_intro,Classical.byContradiction⟩
  refine ⟨number_parse p,(number_conversion ..).mpr (.inr ⟨_,_,p,rfl⟩),iffInt,?_⟩
  cases z with
  | none => exact (bigint_failure ..).mpr (fun h => iffInt.mp h rfl)
  | some _ => exact (bigint_conversion ..).mpr ⟨_,p⟩

/-- If neither a lone surrogate nor a supplementary pair can be part
of an accepted number, a code unit in the surrogate range suffices to
exclude both grammar goals. -/
theorem surrogate (s : JSString) (mem : d ∈ s.val) (lo : 55296 ≤ d.val) (hi : d.val < 57344) :
    ¬ Nonempty (RuntimeParse .StringNumericLiteral s) ∧
    ¬ Nonempty (RuntimeParse .StringIntegerLiteral s) := by
  have bad : ¬ Nonempty (RuntimeParse .StringNumericLiteral s) := by
    intro h
    obtain ⟨_,_,spelling⟩ := (number_iff_spelling s).mp h
    have := spelling.allowed _ (List.mem_map_of_mem mem)
    omega
  exact ⟨bad,fun ⟨p⟩ => bad (number_of_integer p)⟩

/-- An exact characterization of the negative-zero strings that still
convert to BigInt. The minus sign survives in Number but not in ℤ. -/
theorem negative_integer (cfg : RealmOptions) (s : JSString) (i : Int) :
    (toNumber cfg (.string s) = .done .negZero ∧ toBigInt cfg (.string s) = .done i) ↔
    i = 0 ∧ ∃ l ds r, s.val.map Fin.val = l ++ (45 :: ds) ++ r ∧ Spaces l ∧
      ds ≠ [] ∧ (∀ d ∈ ds, d = 48) ∧ Spaces r := by
  rw [negative_zero,bigint_conversion]
  constructor
  · rintro ⟨neg,_,form⟩
    generalize raw : s.val.map Fin.val = us at neg
    cases neg with
    | @decimal l w f dot es e r before m exp after small =>
      have also := Spelling.padded before (.decimal .minus m exp) after
      unfold Sign.write at also
      rw [← raw] at also
      have eq := (form.unique also).2
      split at eq
      · cases eq
      next absentCase =>
        have off : dot = false ∧ es = [] := by simpa using absentCase
        obtain ⟨rfl,rfl⟩ := off
        have noFraction := m.nodot rfl
        subst f
        cases exp
        have zeros := integer_zero cfg.roundUp w m.whole small
        refine ⟨?_,_,_,_,?_,before,by simpa using m.nonempty,zeros,after⟩
        · simpa [Sign.integer,Number.signed,DecimalMV.value_zeros w zeros] using eq
        · simp [mantissa]
  · rintro ⟨rfl,l,ds,r,raw,before,ne,zeros,after⟩
    rw [raw]
    have m : Mantissa ds [] false := by
      refine ⟨fun d hd => ?_,by simp [DecimalMV.Valid],fun _ => rfl,by simpa⟩
      rw [zeros d hd]; decide
    have small := zero_digits (w := ds) (f := []) (by simpa using zeros) 0 cfg.roundUp
    have num := NegativeZero.decimal before m .absent after small
    have form := Spelling.padded before (.decimal .minus m .absent) after
    simp only [List.append_nil,mantissa,Sign.write,Bool.false_eq_true,ite_false] at num form
    exact ⟨num,_,by simpa [Sign.integer,Number.signed,DecimalMV.value_zeros ds zeros] using form⟩

end Ecma262.StringNumericAudit
