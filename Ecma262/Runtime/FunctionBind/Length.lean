module

public import Ecma262.Runtime.FunctionBind.Exotic
public import Ecma262.Runtime.OperatorsAudit.Binary

@[expose] public section

namespace Ecma262.Runtime.FunctionBind
open ReferenceRecords
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
open OperatorsAudit (followed_assoc)

def integer : Number → Extended
  | .inf sign => .inf sign
  | n => .finite n.intForBits

theorem integer_eq (cfg : RealmOptions) (n : Number) :
    toIntegerOrInfinity cfg (.number n) = .done (integer n) := by
  cases n <;> rfl

/-- The subtraction takes place on mathematical integers before
conversion back to binary64, including for lengths exceeding 2^53. -/
def subtract (count : Nat) : Extended → Number
  | .inf false => .inf false
  | .inf true => .zero
  | .finite z => .ofInt (max (z - count) 0)

def adjust (count : Nat) : Value → Number
  | .number n => subtract count (integer n)
  | _ => .zero

theorem truncated (z : Int) (count : Nat) :
    ((z.toNat - count : Nat) : Int) = max (z - count) 0 := by omega

theorem code_length (n : Number) (count : Nat) :
    (if n = .inf false then n else Number.ofInt (n.intForBits.toNat - count : Nat)) =
      adjust count (.number n) := by
  cases n with
  | inf neg =>
    cases neg
    · rfl
    · rw [ite_eq_right (by decide : ¬Number.inf true = .inf false)]; simp only [Number.intForBits,Int.toNat_zero,Nat.zero_sub]
      rfl
  | _ => simp only [reduceCtorEq,ite_false,adjust,integer,subtract,truncated]

theorem clamps (n : Number) (count : Nat) (finite : n ≠ .inf false)
    (small : n.intForBits ≤ count) : adjust count (.number n) = .zero := by
  rw [← code_length,ite_eq_right finite,Nat.sub_eq_zero_of_le (by omega)]
  rfl

theorem nonnegative (n : Number) (count : Nat) :
    adjust count (.number n) = .inf false ∨
      ∃ z : Nat, adjust count (.number n) = .ofInt z ∧
        ((z : Int) = max (n.intForBits - count) 0) := by
  rw [← code_length]
  split
  · exact .inl (by assumption)
  · exact .inr ⟨_,rfl,truncated _ _⟩

/-- HasOwnProperty invokes [[GetOwnProperty]], so an inherited length
alone does not cause any Get. Non-numbers are not coerced. -/
def length (δ : Dispatch) (target : ObjectId) (count : Nat) : Effect Number :=
  followed (method δ target (.own lengthKey)) fun desc =>
  if desc.isSome then followed (method δ target (.get lengthKey (.object target)))
    fun v => success (adjust count v)
  else success .zero

variable {δ : Dispatch} {target : ObjectId} {h final : Heap} {count : Nat}

theorem length_iff :
    length δ target count h final out ↔
      (∃ e, method δ target (.own lengthKey) h final (.error e) ∧ out = .error e) ∨
      (method δ target (.own lengthKey) h final (.ok none) ∧ out = .ok .zero) ∨
      (∃ m d, method δ target (.own lengthKey) h m (.ok (some d)) ∧
        ((∃ e, method δ target (.get lengthKey (.object target)) m final (.error e) ∧ out = .error e) ∨
        ∃ v, method δ target (.get lengthKey (.object target)) m final (.ok v) ∧
          out = .ok (adjust count v))) := by
  unfold length
  constructor
  · rintro (⟨_,d,own,go⟩|error)
    · cases d with
      | none =>
        obtain ⟨rfl,rfl⟩ := go
        exact .inr (.inl ⟨own,rfl⟩)
      | some d =>
        refine .inr (.inr ⟨_,_,own,?_⟩)
        rcases go with ⟨_,_,read,rfl,rfl⟩|err
        · exact .inr ⟨_,read,rfl⟩
        · exact .inl err
    · exact .inl error
  · rintro (bad|⟨read,rfl⟩|⟨_,_,own,bad|⟨_,read,rfl⟩⟩)
    · exact .inr bad
    · exact .inl ⟨_,_,read,rfl,rfl⟩
    · exact .inl ⟨_,_,own,.inr bad⟩
    · exact .inl ⟨_,_,own,.inl ⟨_,_,read,rfl,rfl⟩⟩

end Ecma262.Runtime.FunctionBind
