module

public import Ecma262.Runtime.ParseGlobalsAudit.Prefix

@[expose] public section

namespace Ecma262.Runtime.ParseGlobalsAudit
open Grammar Grammar.StringNumeric NumericText ParseGlobals

abbrev DecimalParse (xs : Source) := Parse {} .StrDecimalLiteral [] (input xs)

theorem decimal_value (up : Choice) {xs : Source} (p : DecimalParse xs) :
    xs ≠ [] ∧ ∃ n, stringNumericValue up (root p) = some n ∧
      decimalNumber up (xs.map Fin.val) = some n ∧ n ≠ .nan := by
  obtain ⟨seen,e⟩ := observed p
  obtain ⟨_,nonempty,_,n,value,computed,ne⟩ := decimal_sound up seen
  rw [e] at nonempty computed
  refine ⟨by simpa using nonempty,n,?_,computed,ne⟩
  obtain ⟨_,h⟩ := seen.form
  rw [h] at value ⊢
  exact value

theorem no_decimal (up : Choice) (xs : Source) :
    decimalNumber up (xs.map Fin.val) = none ↔ ¬ Nonempty (DecimalParse xs) := by
  constructor
  · rintro miss ⟨p⟩
    obtain ⟨_,_,_,scan,_⟩ := decimal_value up p
    rw [scan] at miss
    contradiction
  intro no
  cases h : decimalNumber up (xs.map Fin.val) with
  | none => rfl
  | some n => exact False.elim (no (parse_of_reads (decimal_reads h).2))

def Admits (xs : Source) (k : Nat) : Prop :=
  k ≤ xs.length ∧ Nonempty (DecimalParse (xs.take k))

theorem admits_pos {xs : Source} {k : Nat} (ok : Admits xs k) : 0 < k := by
  obtain ⟨_,⟨p⟩⟩ := ok
  have ne := (decimal_value (fun _ _ => false) p).1
  cases k <;> simp_all

def Longest (xs : Source) (k : Nat) : Prop :=
  Admits xs k ∧ ∀ j, Admits xs j → j ≤ k

theorem search_none (up : Choice) (xs : Source) :
    longestDecimal up (xs.map Fin.val) xs.length = none ↔ ∀ j, ¬ Admits xs j := by
  rw [longestDecimal_none]
  constructor
  · intro no j valid
    have bad := no j (admits_pos valid) valid.1
    rw [← List.map_take,no_decimal] at bad
    exact bad valid.2
  intro no k _ le
  rw [← List.map_take,no_decimal]
  exact fun yes => no k ⟨le,yes⟩

/-- The selected prefix is the longest syntactically admitted one, and
*every* parse of that prefix gives the selected StringNumericValue. -/
theorem search_some (up : Choice) (xs : Source) (k : Nat) (n : Number) :
    longestDecimal up (xs.map Fin.val) xs.length = some (k,n) ↔
    Longest xs k ∧ ∀ p : DecimalParse (xs.take k), stringNumericValue up (root p) = some n := by
  have sound (j : Nat) (m : Number)
      (hit : longestDecimal up (xs.map Fin.val) xs.length = some (j,m)) :
      Longest xs j ∧ ∀ p : DecimalParse (xs.take j), stringNumericValue up (root p) = some m := by
    obtain ⟨_,le,scan,no⟩ := longestDecimal_some _ _ _ _ _ hit
    rw [← List.map_take] at scan
    refine ⟨⟨⟨le,parse_of_reads (decimal_reads scan).2⟩,?_⟩,?_⟩
    · intro i ok
      apply Nat.le_of_not_lt
      intro lt
      specialize no i lt ok.1
      rw [← List.map_take,no_decimal] at no
      exact no ok.2
    intro p
    obtain ⟨_,_,value,e,_⟩ := decimal_value up p
    exact value.trans (e.symm.trans scan)
  refine ⟨sound k n,?_⟩
  rintro ⟨long,all⟩
  cases h : longestDecimal up (xs.map Fin.val) xs.length with
  | none => exact False.elim ((search_none _ _).mp h k long.1)
  | some v =>
    obtain ⟨j,m⟩ := v
    obtain ⟨other,values⟩ := sound j m h
    have same := Nat.le_antisymm (other.2 k long.1) (long.2 j other.1)
    subst j
    obtain ⟨p⟩ := long.1.2
    rw [Option.some.inj ((values p).symm.trans (all p))]

/-- Lines 30466–30472, after the initial ToString call. -/
inductive FloatResult (up : Choice) (s : JSString) : Number → Prop where
  | invalid (t : JSString) (trim : Trimmed s t.val)
      (none : ∀ k, ¬ Admits (UTF16.stringToCodePoints t) k) : FloatResult up s .nan
  | parsed (t : JSString) (trim : Trimmed s t.val)
      (long : Longest (UTF16.stringToCodePoints t) k)
      (p : DecimalParse ((UTF16.stringToCodePoints t).take k))
      (result : stringNumericValue up (root p) = some n) : FloatResult up s n

theorem parse_float_iff (up : Choice) (s : JSString) (n : Number) :
    FloatResult up s n ↔ parseFloatString up s = n := by
  let xs := UTF16.stringToCodePoints (trimmed s)
  have formula : parseFloatString up s =
      match longestDecimal up (xs.map Fin.val) xs.length with
      | some (_,y) => y
      | none => .nan := by
    unfold parseFloatString
    simp only [xs,UTF16.stringToCodePoints,List.map_map,List.length_map]
    rfl
  have uniq (t : JSString) (h : Trimmed s t.val) : t = trimmed s :=
    Subtype.ext ((trimmed_iff s _).mp h)
  rw [formula]
  cases e : longestDecimal up (xs.map Fin.val) xs.length with
  | none =>
    have no := (search_none up xs).mp e
    constructor
    · intro answer
      cases answer with
      | invalid => rfl
      | parsed t h valid _ _ =>
        rw [uniq t h] at valid
        exact False.elim (no _ valid.1)
    rintro rfl
    exact .invalid _ (is_trimmed s) no
  | some v =>
    obtain ⟨k,m⟩ := v
    obtain ⟨long,all⟩ := (search_some up xs _ _).mp e
    constructor
    · intro answer
      cases answer with
      | invalid t h no =>
        rw [uniq t h] at no
        exact False.elim (no _ long.1)
      | @parsed j _ t h valid p value =>
        have tEq := uniq t h
        subst t
        have eq := Nat.le_antisymm (long.2 _ valid.1) (valid.2 _ long.1)
        subst j
        exact Option.some.inj ((all p).symm.trans value)
    rintro rfl
    obtain ⟨p⟩ := long.1.2
    exact .parsed _ (is_trimmed s) long p (all p)

end Ecma262.Runtime.ParseGlobalsAudit
