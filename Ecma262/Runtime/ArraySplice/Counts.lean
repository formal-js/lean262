module

public import Ecma262.Runtime.ArrayMoves.Arithmetic
public import Ecma262.Runtime.ArrayPublic.Receiver

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArraySplice
open ReferenceRecords OperatorsAudit ArrayMoves
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {δ : Dispatch} {r : Realm} {n start del ins i j k : Nat}
  {args : List Value} {h z : Heap}

/-- The second argument is an absolute count. Only the first argument
admits an offset from the end. -/
def clipped (maxCount : Nat) : Extended → Nat
  | .inf true => 0
  | .inf false => maxCount
  | .finite m => (min (max 0 m) (maxCount : Int)).toNat

theorem clipped_eq (n : Nat) (x : Extended) : x.clamp n = clipped n x := by
  cases x with
  | inf s => cases s <;> rfl
  | finite z => simp only [clipped,Extended.clamp]; omega

theorem clipped_le (n : Nat) (x : Extended) : clipped n x ≤ n := by
  rw [← clipped_eq]
  cases x with
  | inf s => cases s <;> simp [Extended.clamp]
  | finite z => exact Nat.min_le_left _ _

/-- Presence is tested independently of the value undefined. With no
arguments the first conversion still occurs. With one argument all
remaining indices are deleted or skipped. -/
def counts (δ : Dispatch) (r : Realm) (n : Nat) (args : List Value) : Effect (Nat × Nat) :=
  followed (clamped δ r (argument args 0) n) fun start =>
  match args with
  | [] => success (start,0)
  | [_] => success (start,n-start)
  | _ :: count :: _ =>
    followed (coercion δ (toIntegerOrInfinity r.options count)) fun amount =>
    success (start,clipped (n-start) amount)

theorem run_counts :
    run δ (ArrayFn.spliceCounts r n args) = counts δ r n args := by
  rcases args with _|⟨x,_|⟨count,xs⟩⟩ <;>
    simp only [ArrayFn.spliceCounts,counts,Bind.bind,pure,run_bind,run_clamped,
      run_coercion,clipped_eq,run_done]

private theorem missing : clamped δ r .undefined n = success 0 := by
  unfold clamped
  have conv : coercion δ (toIntegerOrInfinity r.options .undefined) = success (.finite 0) := rfl
  rw [conv,followed_success]
  simp [clamp]

theorem zero : counts δ r n [] = success (0,0) := by
  unfold counts
  simp only [argument,List.getElem?_nil,Option.getD_none,missing,followed_success]

theorem omitted : counts δ r n [.undefined] = success (0,n) := by
  unfold counts
  simp only [argument,List.getElem?_cons_zero,Option.getD_some,missing,followed_success]
  <;> rfl

theorem explicit (items : List Value) :
    counts δ r n (.undefined :: .undefined :: items) = success (0,0) := by
  unfold counts
  simp only [argument,List.getElem?_cons_zero,Option.getD_some,missing,followed_success]
  change followed (success (.finite 0 : Extended)) _ = _
  rw [followed_success]
  simp [clipped,Int.min_eq_left (Int.natCast_nonneg n)]

theorem counts_ok (x count : Value) (items : List Value) :
    counts δ r n (x :: count :: items) h z (.ok (start,del)) ↔
      ∃ m a d, coercion δ (toIntegerOrInfinity r.options x) h m (.ok a) ∧
        coercion δ (toIntegerOrInfinity r.options count) m z (.ok d) ∧
        start = clamp n a ∧ del = clipped (n-start) d := by
  simp only [counts,clamped,show argument (x::count::items) 0 = x from rfl,
    followed_assoc,followed_success]
  simp only [followed_ok,success,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,first,_,_,second,rfl,rfl,rfl⟩
    exact ⟨_,_,_,first,second,rfl,rfl⟩
  · rintro ⟨_,_,_,first,second,rfl,rfl⟩
    exact ⟨_,_,first,_,_,second,rfl,rfl,rfl⟩

theorem counts_error (x count : Value) (items : List Value) :
    counts δ r n (x :: count :: items) h z (.error err) ↔
      coercion δ (toIntegerOrInfinity r.options x) h z (.error err) ∨
      ∃ m a, coercion δ (toIntegerOrInfinity r.options x) h m (.ok a) ∧
        coercion δ (toIntegerOrInfinity r.options count) m z (.error err) := by
  simp [counts,clamped,show argument (x::count::items) 0 = x from rfl,
    followed_assoc,followed_success]
  simp [followed_error,success]

theorem valid (pass : counts δ r n args h z (.ok (start,del))) : start + del ≤ n := by
  unfold counts at pass
  obtain ⟨m,s,first,rest⟩ := followed_ok.mp pass
  have bound := clamped_le first
  rcases args with _|⟨x,_|⟨count,xs⟩⟩
  · cases Except.ok.inj rest.2; omega
  · cases Except.ok.inj rest.2; omega
  · obtain ⟨_,a,_,last⟩ := followed_ok.mp rest
    have := clipped_le (n-s) a
    cases Except.ok.inj last.2
    omega

/-- After clamping, no truncating natural subtraction affects either
the length guard or the final length assignment. -/
theorem length_math (bound : start + del ≤ n) :
    ((n + ins - del : Nat) : Int) = (n : Int) + ins - del ∧
    0 ≤ (n : Int) + ins - del ∧
    n + ins - del = n - del + ins ∧
    start + ins ≤ n + ins - del ∧
    (n + ins - del > 2^53-1 ↔ (n : Int) + ins - del > 2^53-1) := by omega

end Ecma262.Runtime.ArraySplice
