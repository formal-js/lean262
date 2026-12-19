module

public import Ecma262.Runtime.SourceAgreement.Localization.Point
public import Ecma262.Grammar.StringNumeric.DecimalSound

@[expose] public section

namespace Ecma262.Runtime.LiteralAudit
open Grammar NumericText StringNumeric
open SourceAgreement.Localization
open SourceAgreement.Localization.Numerals
open SourceAgreement.Localization.Quoted (Hit)

variable {ds : List Nat} {c : Config} {xs : List Node} {nt : NT}

/-- The spelling preserved by the lexical proof is the actual token
text. There is no reduction modulo the code point bound. -/
theorem text (h : Read c nt ρ ds xs) :
    (make nt ρ ds xs).text = ds := by
  obtain ⟨ps,rfl,_⟩ := h
  rw [make,Numerals.spelling]
  exact Notation.spelling_input _

theorem lexical (t : Token) (p : Parse c nt [] (input t.text)) :
    ∃ xs, root p = make nt Lexical.clear (t.text.map Fin.val) xs ∧
      Hit c nt (t.text.map Fin.val) [] xs := by
  generalize k : input t.text = ts at p
  cases p with
  | @call _ _ _ _ part _ _ _ rule en sub check next =>
    cases next
    rw [List.append_nil] at k
    subst part
    exact ⟨_,by rw [make,Numerals.spelling];simp only [root,List.append_nil];rfl,t.text,[],rfl,rfl,_,rule,en,check,sub,rfl⟩

def removeSeparators (ds : List Nat) := ds.filter (· != 95)

theorem remove_append (a b : List Nat) :
    removeSeparators (a ++ b) = removeSeparators a ++ removeSeparators b :=
  List.filter_append a b

theorem remove_cons (ne : d ≠ 95) (tail : List Nat) :
    removeSeparators (d :: tail) = d :: removeSeparators tail := by
  simp [removeSeparators,ne]

theorem decimal_codes (alphabet : letters ds)
    (start : ∃ d tail, ds = d :: tail ∧ Dig d) :
    DecimalMV.Valid (removeSeparators ds) ∧ removeSeparators ds ≠ [] := by
  constructor
  · intro d m
    obtain ⟨mem,ok⟩ := List.mem_filter.mp m
    exact (alphabet d mem).resolve_right (bne_iff_ne.mp ok)
  obtain ⟨d,tail,rfl,lo,hi⟩ := start
  rw [remove_cons (by omega)]
  simp

theorem base_codes {b : Base} (dig : Digits b ds xs) :
    (∀ c ∈ removeSeparators ds, c ∈ b.codes) ∧ removeSeparators ds ≠ [] := by
  constructor
  · intro d m
    obtain ⟨mem,ok⟩ := List.mem_filter.mp m
    exact (dig.symbols d mem).resolve_right (bne_iff_ne.mp ok)
  obtain ⟨d,ok,tail,rfl⟩ := dig.leading
  rw [remove_cons (not_separator _ ok)]
  simp

def weight (d : Nat) := if d ≤ 57 then d-48 else if d ≤ 70 then d-55 else d-87

theorem digit_eq {b : Base} (m : d ∈ b.codes) : digitValue d = weight d := by
  have valid := (b.mem_codes d).mp m
  have limit : b.radix.val ≤ 16 := by cases b <;> decide
  unfold digitValue weight at *
  repeat first | omega | split at *

/-- The positional MV recurrence, including leading zeros, agrees with
the executable decoder used for integer numerals and escape sequences. -/
theorem digits_mv (b : Base) (alphabet : ∀ c ∈ ds, c ∈ b.codes) (ne : ds ≠ []) :
    readDigits b.radix ds = some (numeralValue b.radix.val ds) := by
  let step : Nat → Nat → Option Nat := fun acc c => do
    guard (digitValue c < b.radix.val)
    pure (acc * b.radix.val + digitValue c : Nat)
  have aux (xs : List Nat) (valid : ∀ c ∈ xs, c ∈ b.codes) (a : Nat) :
      xs.foldlM step a = some (xs.foldl (fun n c => b.radix.val*n + weight c) a) := by
    induction xs generalizing a with
    | nil => rfl
    | cons d xs ih =>
      have mem := valid d (.head _)
      have lt := (b.mem_codes d).mp mem
      have next : step a d = some (b.radix.val*a + weight d) := by
        simp only [step,guard,lt,ite_true]
        rw [digit_eq mem,Nat.mul_comm a]
        rfl
      rw [List.foldlM_cons,next]
      exact ih (fun c m => valid c (.tail _ m)) _
  cases ds with
  | nil => contradiction
  | cons d ds => exact aux _ alphabet 0

theorem mv_bound (b : Base) (alphabet : ∀ c ∈ ds, c ∈ b.codes) :
    numeralValue b.radix.val ds < b.radix.val ^ ds.length := by
  generalize eq : ds.reverse = ys
  have eq2 := congrArg List.reverse eq
  rw [List.reverse_reverse] at eq2
  rw [eq2] at alphabet ⊢
  clear eq eq2
  induction ys with
  | nil => exact Nat.zero_lt_one
  | cons d ys ih =>
    rw [List.reverse_cons] at alphabet ⊢
    let ds := ys.reverse
    specialize ih (fun c m => alphabet c (List.mem_append_left _ m))
    have m := alphabet d (by simp)
    have lt := (b.mem_codes d).mp m
    rw [digit_eq m] at lt
    rw [List.length_append,List.length_singleton,Nat.pow_succ,Nat.mul_comm _ b.radix.val]
    change _ < b.radix.val * b.radix.val ^ ds.length
    simp only [numeralValue,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have bound := Nat.mul_le_mul_left b.radix.val ih
    rw [Nat.mul_succ] at bound
    unfold numeralValue at bound
    unfold weight at lt
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) bound

end Ecma262.Runtime.LiteralAudit
