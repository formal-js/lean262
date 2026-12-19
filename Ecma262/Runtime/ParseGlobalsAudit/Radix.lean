module

public import Ecma262.Runtime.ParseGlobalsAudit.Digits

@[expose] public section

namespace Ecma262.Runtime.ParseGlobalsAudit
open ParseGlobals NumericText

/-- Sign removal precedes prefix selection. An absent sign leaves the
input untouched, including the empty input. -/
def Sign (xs : List Nat) (neg : Bool) (body : List Nat) : Prop :=
  (xs = 45 :: body ∧ neg = true) ∨ (xs = 43 :: body ∧ neg = false) ∨
  (xs.head? ≠ some 45 ∧ xs.head? ≠ some 43 ∧ body = xs ∧ neg = false)

theorem sign_iff (xs : List Nat) (neg : Bool) (body : List Nat) :
    Sign xs neg body ↔ sign xs = (neg,body) := by
  cases xs with
  | nil => simp [Sign,sign,and_comm]
  | cons c cs =>
    by_cases p : c = 43
    · subst c; simp [Sign,sign,eq_comm,and_comm]
    by_cases m : c = 45
    · subst c; simp [Sign,sign,eq_comm,and_comm]
    simp [Sign,sign,p,m]
    exact and_comm.trans (and_congr Iff.rfl eq_comm)

def Acceptable (r : Int) := r = 0 ∨ 2 ≤ r ∧ r ≤ 36

def Strips (r : Int) (xs : List Nat) : Prop :=
  (r = 0 ∨ r = 16) ∧ (xs.take 2 = [48,120] ∨ xs.take 2 = [48,88])

def Selection (r : Int) (xs : List Nat) (base : Radix) (rest : List Nat) : Prop :=
  Acceptable r ∧ ((Strips r xs ∧ base.val = 16 ∧ rest = xs.drop 2) ∨
    (¬ Strips r xs ∧ (base.val : Int) = (if r = 0 then 10 else r) ∧ rest = xs))

def ordinary (r : Int) (xs : List Nat) : Option (Radix × List Nat) :=
  if r = 0 then some (decimal,xs)
  else if h : 2 ≤ r ∧ r ≤ 36 then some (⟨r.toNat,by omega⟩,xs) else none

theorem ordinary_iff (r : Int) (xs : List Nat) (base : Radix) (rest : List Nat) :
    ordinary r xs = some (base,rest) ↔
    Acceptable r ∧ (base.val : Int) = (if r = 0 then 10 else r) ∧ rest = xs := by
  unfold ordinary Acceptable
  split
  · subst r; simp [Subtype.ext_iff,decimal,eq_comm]; omega
  next ne =>
    split
    next h =>
      simp only [h,ne,true_and,or_true,Option.some.injEq,Prod.mk.injEq,Subtype.ext_iff]
      constructor <;> rintro ⟨e,rfl⟩ <;> exact ⟨by omega,rfl⟩
    next bad => simp [bad,ne]

theorem select_shape (r : Int) (xs : List Nat) :
    (Strips r xs ∧ selectRadix r xs = some (⟨16,by decide⟩,xs.drop 2)) ∨
    (¬ Strips r xs ∧ selectRadix r xs = ordinary r xs) := by
  by_cases h : r = 0 ∨ r = 16
  · cases xs with
    | nil => exact .inr ⟨by simp [Strips],by simp [selectRadix,h];rfl⟩
    | cons c cs =>
      by_cases first : c = 48
      · subst c
        cases cs with
        | nil => exact .inr ⟨by simp [Strips],by simp [selectRadix,h];rfl⟩
        | cons d ds =>
          by_cases next : d = 88 ∨ d = 120
          · exact .inl ⟨by simp [Strips,h,or_comm,next],by simp [selectRadix,h,next]⟩
          · exact .inr ⟨by simp [Strips,h,or_comm,next],by simp [selectRadix,h,next];rfl⟩
      · exact .inr ⟨by simp [Strips,first],by simp [selectRadix,h,first];rfl⟩
  exact .inr ⟨by simp [Strips,h],by simp [selectRadix,h];rfl⟩

theorem select_iff (r : Int) (xs : List Nat) (base : Radix) (rest : List Nat) :
    Selection r xs base rest ↔ selectRadix r xs = some (base,rest) := by
  rcases select_shape r xs with ⟨strip,eq⟩|⟨keep,eq⟩
  · have valid : Acceptable r := by have := strip.1; unfold Acceptable; omega
    simp [Selection,strip,valid,eq,Subtype.ext_iff,eq_comm]
  simp [Selection,keep,eq,ordinary_iff]

theorem select_none (r : Int) (xs : List Nat) :
    selectRadix r xs = none ↔ ¬ Acceptable r := by
  rcases select_shape r xs with ⟨strip,eq⟩|⟨_,eq⟩
  · have valid : Acceptable r := by have := strip.1; unfold Acceptable; omega
    simp [valid,eq]
  rw [eq,ordinary]
  split <;> simp_all [Acceptable]

end Ecma262.Runtime.ParseGlobalsAudit
