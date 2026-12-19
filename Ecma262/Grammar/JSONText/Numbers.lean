module

public import Ecma262.Runtime.JSONParse
public import Ecma262.Grammar.StringNumeric

@[expose] public section

namespace Ecma262.Grammar.JSONText
open Ecma262.Runtime.JSON NumericText StringNumeric
abbrev Digits := List Nat

/- ECMA-404 §8. The exponents have their own sign production. Leading
zeroes are permitted there and in the fraction but not in the integer.
The syntax places no upper bound on either the mantissa or exponent. -/
inductive SignedDigits : Digits → Prop where
  | plain (digits : DecimalMV.Valid ds) (nonempty : ds ≠ []) : SignedDigits ds
  | plus (digits : DecimalMV.Valid ds) (nonempty : ds ≠ []) : SignedDigits (43 :: ds)
  | minus (digits : DecimalMV.Valid ds) (nonempty : ds ≠ []) : SignedDigits (45 :: ds)

inductive Exp : Digits → Prop where
  | absent : Exp []
  | present (marker : e = 69 ∨ e = 101) (power : SignedDigits xs) : Exp (e :: xs)

inductive Suffix : Digits → Prop where
  | whole (exp : Exp xs) : Suffix xs
  | point (frac : DecimalMV.Valid ds) (nonempty : ds ≠ []) (exp : Exp xs) :
      Suffix (46 :: ds ++ xs)

inductive Unsigned : Digits → Prop where
  | zero (tail : Suffix xs) : Unsigned (48 :: xs)
  | positive (first : 49 ≤ d ∧ d ≤ 57) (digits : DecimalMV.Valid ds) (tail : Suffix xs) :
      Unsigned (d :: ds ++ xs)

inductive NumberSyntax : Digits → Prop where
  | positive (body : Unsigned xs) : NumberSyntax xs
  | negative (body : Unsigned xs) : NumberSyntax (45 :: xs)

theorem decimalDigit (d : Nat) : Runtime.JSON.digit d = true ↔ 48 ≤ d ∧ d ≤ 57 := by simp [Runtime.JSON.digit]

theorem allDigits (ds : Digits) : ds.all Runtime.JSON.digit = true ↔ DecimalMV.Valid ds :=
  by simp [List.all_eq_true,decimalDigit,DecimalMV.Valid]

theorem valid_tail (h : DecimalMV.Valid (d::ds)) : DecimalMV.Valid ds :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem unsigned_sign (h : DecimalMV.Valid ds) (ne : ds ≠ []) :
    sign ds = (false,ds) := by
  cases ds with
  | nil => contradiction
  | cons d ds =>
    have := h d (by simp)
    unfold sign
    split <;> simp_all <;> omega

theorem SignedDigits.read (h : SignedDigits xs) : ∃ n, signedInteger xs = some n := by
  cases h with
  | plain ds nonempty => simp [signedInteger,unsigned_sign ds nonempty,read_decimal _ ds nonempty]
  | plus ds nonempty | minus ds nonempty =>
    simp [signedInteger,sign,read_decimal _ ds nonempty]

theorem Exp.read (h : Exp xs) : ∃ n, ExponentText xs n := by
  cases h with
  | absent => exact ⟨_,.absent⟩
  | present marker power =>
    obtain ⟨n,read⟩ := power.read
    exact ⟨_,.present marker read⟩

theorem Exp.stop (h : Exp xs) : xs.dropWhile Runtime.JSON.digit = xs := by
  cases h with
  | absent => rfl
  | present marker _ => rcases marker with rfl | rfl <;> rfl

theorem Suffix.stop (h : Suffix xs) : xs.dropWhile Runtime.JSON.digit = xs := by
  cases h with
  | whole exp => exact exp.stop
  | point => rfl

def powerDigits (xs : Digits) : Digits :=
  match xs with
  | 43 :: ds | 45 :: ds => ds
  | _ => xs

theorem present_exp (e : Nat) (xs : Digits) :
    exponentPart (e :: xs) = true ↔
    (e = 69 ∨ e = 101) ∧ powerDigits xs ≠ [] ∧ DecimalMV.Valid (powerDigits xs) := by
  change ((_ || _) && !(powerDigits xs).isEmpty && (powerDigits xs).all Runtime.JSON.digit) = _ ↔ _
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',
    allDigits,and_assoc]
  simp

theorem exponent_complete (h : Exp xs) : exponentPart xs = true := by
  cases h with
  | absent => rfl
  | present marker power =>
    refine (present_exp _ _).mpr ⟨marker,?_⟩
    cases power with
    | plus ds ne | minus ds ne => exact ⟨ne,ds⟩
    | plain ds ne =>
      rename_i ys
      have eq : powerDigits ys = ys := by
        cases ys with
        | nil => rfl
        | cons d ds' =>
          have := ds d (by simp)
          unfold powerDigits
          split <;> simp_all <;> omega
      rw [eq]
      exact ⟨ne,ds⟩

theorem exponent_sound (h : exponentPart xs = true) : Exp xs := by
  cases xs with
  | nil => exact .absent
  | cons e rest =>
    obtain ⟨m,ne,ds⟩ := (present_exp _ _).mp h
    refine .present m ?_
    unfold powerDigits at ne ds
    split at ne
    · exact .plus ds ne
    · exact .minus ds ne
    · split at ds
      · rename_i h _; exact False.elim (h _ rfl)
      · rename_i _ h; exact False.elim (h _ rfl)
      · exact .plain ds ne

theorem fraction_complete (h : Suffix xs) : fractionPart xs = true := by
  cases h with
  | whole exp =>
    have done := exponent_complete exp
    cases exp with
    | absent => rfl
    | present m _ => rcases m with rfl | rfl <;> exact done
  | @point ds xs valid ne exp =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      have first := (decimalDigit d).mpr (valid d (by simp))
      rw [List.cons_append,List.cons_append,fractionPart,first,Bool.true_and]
      rw [List.dropWhile_append_of_pos (List.all_eq_true.mp ((allDigits ds).mpr (valid_tail valid))),
        exp.stop]
      exact exponent_complete exp

theorem take_digits (xs : Digits) : DecimalMV.Valid (xs.takeWhile Runtime.JSON.digit) :=
  by
    induction xs with
    | nil => simp [DecimalMV.Valid]
    | cons x xs ih =>
      cases ok : Runtime.JSON.digit x
      · simp [List.takeWhile,ok,DecimalMV.Valid]
      · simp only [List.takeWhile,ok]
        intro d mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact (decimalDigit _).mp ok
        · exact ih _ rest

theorem fraction_sound (h : fractionPart xs = true) : Suffix xs := by
  unfold fractionPart at h
  split at h
  · rename_i d rest
    obtain ⟨first,exp⟩ := Bool.and_eq_true_iff.mp h
    have valid : DecimalMV.Valid (d :: rest.takeWhile Runtime.JSON.digit) := by
      intro x mem
      rcases List.mem_cons.mp mem with rfl | sub
      · exact (decimalDigit _).mp first
      · exact take_digits _ x sub
    simpa using Suffix.point valid (by simp) (exponent_sound exp)
  · exact .whole (exponent_sound h)

def integral : Digits → Bool
  | [] => false
  | 48 :: rest => fractionPart rest
  | d :: rest => Runtime.JSON.digit d && fractionPart (rest.dropWhile Runtime.JSON.digit)

theorem integral_complete (h : Unsigned xs) : integral xs = true := by
  cases h with
  | zero tail => exact fraction_complete tail
  | @positive d ds xs first digits tail =>
    have ok := (decimalDigit d).mpr (by omega)
    rw [List.cons_append,integral.eq_3 _ _ (by omega),ok,Bool.true_and]
    rw [List.dropWhile_append_of_pos (List.all_eq_true.mp ((allDigits ds).mpr digits)),tail.stop]
    exact fraction_complete tail

theorem integral_sound (h : integral xs = true) : Unsigned xs := by
  cases xs with
  | nil => contradiction
  | cons d rest =>
    by_cases zero : d = 48
    · subst d
      exact .zero (fraction_sound h)
    · rw [integral.eq_3 _ _ zero] at h
      obtain ⟨hd,tail⟩ := Bool.and_eq_true_iff.mp h
      have bound := (decimalDigit d).mp hd
      simpa using Unsigned.positive (d := d) (by omega) (take_digits rest) (fraction_sound tail)

theorem Unsigned.head (h : Unsigned xs) :
    ∃ d ds, xs = d :: ds ∧ 48 ≤ d ∧ d ≤ 57 := by
  cases h with
  | zero _ => exact ⟨48,_,rfl,by decide,by decide⟩
  | positive first _ _ => exact ⟨_,_,rfl,by omega,first.2⟩

theorem number_exact (xs : Digits) : numberToken xs = true ↔ NumberSyntax xs := by
  have shape : numberToken xs = integral (match xs with | 45 :: tail => tail | _ => xs) := by
    unfold numberToken
    rw [integral.eq_def]
    split <;> simp_all <;> split <;> simp_all
  rw [shape]
  constructor
  · intro h
    split at h
    · exact .negative (integral_sound h)
    · exact .positive (integral_sound h)
  · intro syntaxOk
    cases syntaxOk with
    | positive body =>
      obtain ⟨d,ds,rfl,first⟩ := body.head
      split
      · rename_i eq; simp at eq; omega
      · exact integral_complete body
    | negative body => exact integral_complete body

theorem Unsigned.parts (h : Unsigned xs) :
    ∃ w tail, xs = w ++ tail ∧ DecimalMV.Valid w ∧ w ≠ [] ∧ Suffix tail := by
  cases h with
  | zero tail => exact ⟨[48],_,rfl,by simp [DecimalMV.Valid],by decide,tail⟩
  | @positive d ds xs first digits tail =>
    refine ⟨d::ds,xs,rfl,?_,by simp,tail⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | inner
    · omega
    · exact digits x inner

theorem Suffix.parts (h : Suffix xs) (w : Digits) :
    ∃ f dot es n, w ++ xs = mantissa w f dot ++ es ∧ DecimalMV.Valid f ∧
      (dot = false → f = []) ∧ ExponentText es n := by
  cases h with
  | whole exp =>
    obtain ⟨_,ok⟩ := exp.read
    exact ⟨[],false,_,_,rfl,by simp [DecimalMV.Valid],by simp,ok⟩
  | point valid ne exp =>
    obtain ⟨_,ok⟩ := exp.read
    exact ⟨_,true,_,_,by simp [mantissa],valid,by simp,ok⟩

/-- Sign handling occurs after applying RoundMVResult to the unsigned
mantissa. This includes negative zero, underflow and overflow. -/
theorem NumberSyntax.decimal (choice : Choice) (h : NumberSyntax xs) :
    ∃ n, decimalNumber choice xs = some n := by
  obtain ⟨neg,us,spell,valid⟩ : ∃ neg us, sign xs = (neg,us) ∧ Unsigned us := by
    cases h with
    | negative body => exact ⟨true,_,rfl,body⟩
    | positive body =>
      obtain ⟨d,ds,rfl,first⟩ := body.head
      refine ⟨false,d::ds,?_,body⟩
      unfold sign
      split <;> simp_all <;> omega
  obtain ⟨w,tail,rfl,whole,ne,ending⟩ := valid.parts
  obtain ⟨f,dot,es,n,eq,frac,nodot,exp⟩ := ending.parts w
  rw [eq] at spell
  exact ⟨_,decimal_scanner choice whole frac nodot (by simp [ne]) exp spell⟩

end Ecma262.Grammar.JSONText
