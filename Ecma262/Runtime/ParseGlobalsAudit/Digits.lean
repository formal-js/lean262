module

public import Ecma262.Runtime.ParseGlobalsAudit.Prefix

@[expose] public section

namespace Ecma262.Runtime.ParseGlobalsAudit
open ParseGlobals NumericText Grammar

/-- A radix digit is a decimal digit or the corresponding upper- or
lower-case ASCII letter. All three cases must lie below the radix. -/
def Digit (base : Radix) (c v : Nat) : Prop :=
  v < base.val ∧ ((v < 10 ∧ c = 48 + v) ∨
    (10 ≤ v ∧ (c = 65 + (v - 10) ∨ c = 97 + (v - 10))))

def IsDigit (base : Radix) (c : Nat) := ∃ v, Digit base c v

theorem digit_iff (base : Radix) (c v : Nat) :
    Digit base c v ↔ v = digitValue c ∧ v < base.val := by
  have bound := base.property
  unfold Digit digitValue
  repeat first | omega | split

theorem isDigit_iff (base : Radix) (c : Nat) :
    IsDigit base c ↔ decide (digitValue c < base.val) = true := by
  simp [IsDigit,digit_iff]

/-- A positional expansion, independently of the left-to-right integer
accumulator. The exponent of a digit is the number of digits after it. -/
inductive Represents (base : Radix) : List Nat → Nat → Prop where
  | empty : Represents base [] 0
  | cons (digit : Digit base c d) (rest : Represents base cs n) :
      Represents base (c :: cs) (d * base.val^cs.length + n)

theorem accumulate (base : Radix) (ds : List Nat) (a : Nat) :
    ds.foldl (fun n d => n * base.val + digitValue d) a =
      a * base.val ^ ds.length + integerValue base ds := by
  induction ds generalizing a with
  | nil => simp [integerValue]
  | cons d ds ih =>
    unfold integerValue
    rw [List.foldl_cons,List.foldl_cons,ih,ih,List.length_cons,Nat.pow_succ,Nat.add_mul,
      Nat.mul_right_comm a base.val,Nat.mul_assoc]
    simp [Nat.add_assoc,integerValue]

theorem append_value (b : Radix) (xs ys : List Nat) :
    integerValue b (xs ++ ys) = integerValue b xs * b.val ^ ys.length + integerValue b ys := by
  unfold integerValue
  rw [List.foldl_append,accumulate]
  rfl

theorem represents_iff (b : Radix) (ds : List Nat) (n : Nat) :
    Represents b ds n ↔ (∀ c ∈ ds, IsDigit b c) ∧ integerValue b ds = n := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨by simp,rfl⟩
    | @cons c d cs m digit _ ih =>
      refine ⟨by simpa using And.intro (show IsDigit b c from ⟨d,digit⟩) ih.1,?_⟩
      change integerValue b ([c] ++ cs) = _
      rw [append_value,ih.2]
      simp [integerValue,(digit_iff b c d).mp digit |>.1]
  rintro ⟨ok,rfl⟩
  induction ds with
  | nil => exact .empty
  | cons c cs ih =>
    obtain ⟨d,hd⟩ := ok c (.head _)
    have eq : integerValue b (c :: cs) = d * b.val ^ cs.length + integerValue b cs := by
      change integerValue b ([c] ++ cs) = _
      rw [append_value]
      simp [integerValue,(digit_iff b c d).mp hd |>.1]
    rw [eq]
    exact .cons hd (ih (fun _ h => ok _ (.tail _ h)))

def replaceAfterTwenty (ds : List Nat) := ds.take 20 ++ List.replicate (ds.length - 20) 48

theorem zero_value (ds : List Nat) (zeros : ∀ c ∈ ds, c = 48) :
    integerValue decimal ds = 0 := by
  induction ds with
  | nil => rfl
  | cons c cs ih =>
    have h := zeros c (.head _)
    subst c
    exact ih (fun _ m => zeros _ (.tail _ m))

theorem replacement_value (leading significant : List Nat) (zeros : ∀ c ∈ leading, c = 48) :
    integerValue decimal (leading ++ replaceAfterTwenty significant) =
      integerValue decimal (significant.take 20) * 10^(significant.length - 20) := by
  rw [append_value,zero_value leading zeros,replaceAfterTwenty,append_value,zero_value (List.replicate _ _) (by simp_all)]
  simp [decimal]

theorem replacement_valid (leading significant : List Nat)
    (ok : ∀ c ∈ leading ++ significant, IsDigit decimal c) :
    ∀ c ∈ leading ++ replaceAfterTwenty significant, IsDigit decimal c := by
  intro c h
  simp only [replaceAfterTwenty,List.mem_append,List.mem_replicate] at h
  rcases h with before|front|⟨_,rfl⟩
  · exact ok c (List.mem_append_left _ before)
  · exact ok c (List.mem_append_right _ (List.mem_of_mem_take front))
  · exact ⟨0,by simp [Digit,decimal]⟩

/-- Trailing zeroes beyond the twentieth place are already zero. Counting
them or excluding them from the significant digits makes no difference. -/
theorem replacement_when_short (ds : List Nat) (short : (DecimalMV.stripEnd ds).length ≤ 20) :
    replaceAfterTwenty ds = ds := by
  have tail : ds.drop 20 = List.replicate (ds.length - 20) 48 := by
    refine List.eq_replicate_iff.mpr ⟨List.length_drop,?_⟩
    obtain ⟨zeros,e,ok⟩ := DecimalMV.trailing_zeros ds
    intro c h
    rw [e,List.drop_append,List.drop_eq_nil_of_le short,List.nil_append] at h
    exact ok c (List.mem_of_mem_drop h)
  rw [replaceAfterTwenty,← tail,List.take_append_drop]

def DecimalChoice (policy : ParseIntPolicy) (digits : List Nat) (n : Int) : Prop :=
  ∃ leading sig, Initial (· = 48) digits leading sig ∧
    ∃ m, Represents decimal
      (if (DecimalMV.stripEnd sig).length > 20 ∧ policy.zeroAfterTwenty digits then
         leading ++ replaceAfterTwenty sig else digits) m ∧ n = Int.ofNat m

theorem decimal_choice_iff (policy : ParseIntPolicy) (ds : List Nat) (n : Int)
    (valid : ∀ c ∈ ds, IsDigit decimal c) :
    DecimalChoice policy ds n ↔ n = mathInt policy decimal ds := by
  let zeros := ds.takeWhile (· == 48)
  let sig := ds.dropWhile (· == 48)
  have split : Initial (· = 48) ds zeros sig :=
    (initial_iff (p := (· == 48)) (by simp) _ _ _).mpr ⟨rfl,rfl⟩
  have pref : ∀ c ∈ zeros ++ sig, IsDigit decimal c := by rwa [← split.1]
  have ok := replacement_valid zeros sig pref
  have eq := replacement_value zeros sig split.2.1
  have zero : ∀ c : Nat, c = 48 ↔ (c == 48) = true := by simp
  let chosen := if (DecimalMV.stripEnd sig).length > 20 ∧ policy.zeroAfterTwenty ds then
    zeros ++ replaceAfterTwenty sig else ds
  simp only [DecimalChoice,initial_iff zero,and_assoc,exists_and_left,exists_eq_left,
    represents_iff,exists_eq_left']
  change (∀ c ∈ chosen, IsDigit decimal c) ∧ n = Int.ofNat (integerValue decimal chosen) ↔ _
  unfold chosen
  have base : mathInt policy decimal ds =
      if sig.length > 20 ∧ policy.zeroAfterTwenty ds then
        Int.ofNat (integerValue decimal (sig.take 20) * 10^(sig.length-20))
      else Int.ofNat (integerValue decimal ds) := by
    simp [mathInt,decimal,sig]
  rw [base,← eq]
  by_cases short : (DecimalMV.stripEnd sig).length ≤ 20
  · rw [replacement_when_short sig short,← split.1]
    simp [Nat.not_lt.mpr short]
    exact fun _ => valid
  obtain ⟨tail,e,_⟩ := DecimalMV.trailing_zeros sig
  have len := congrArg List.length e
  rw [List.length_append] at len
  simp [show (DecimalMV.stripEnd sig).length > 20 by omega,show sig.length > 20 by omega]
  cases policy.zeroAfterTwenty ds <;> simp
  · exact fun _ => valid
  · exact fun _ c h => ok c (List.mem_append.mpr h)

/-- Only the non-reserved radices supply an externally chosen integer.
The hook receives the exact integer derived from the positional expansion.
The draft puts no numerical error bound on that choice (lines 311, 30503). -/
def MathInteger (policy : ParseIntPolicy) (base : Radix) (ds : List Nat) (n : Int) : Prop :=
  ∃ m, Represents base ds m ∧
    if h : base.val ∉ [2,4,8,10,16,32] then n = policy.otherInteger ⟨base,h⟩ ds m
    else if base = decimal then DecimalChoice policy ds n else n = Int.ofNat m

theorem math_integer_iff (policy : ParseIntPolicy) (base : Radix) (ds : List Nat) (n : Int) :
    MathInteger policy base ds n ↔
      (∀ c ∈ ds, IsDigit base c) ∧ n = mathInt policy base ds := by
  simp only [MathInteger,represents_iff,and_assoc,exists_and_left,exists_eq_left']
  apply and_congr_right
  intro ok
  by_cases dec : base = decimal
  · subst base
    simpa [decimal] using decimal_choice_iff policy ds n ok
  have ne : base.val ≠ 10 := fun e => dec (Subtype.ext e)
  simp [mathInt,ne,dec]
  split <;> rfl

end Ecma262.Runtime.ParseGlobalsAudit
