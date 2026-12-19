import Ecma262.Runtime.DestructuringAudit.Fresh

namespace Checks.DestructuringAudit.Fresh
open Ecma262 Ecma262.Runtime Ecma262.Runtime.DestructuringAudit
open Ecma262.Runtime.DestructuringAudit.Fresh

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

variable {h : Heap} {o : ObjectId} {c : Cell} {r : Realm}

theorem boundary (s : JSString)
    (format : Number.ToString (Number.ofInt 4294967295) decimal s) :
    Ordinary.arrayIndex (.str s) = none ∧ Key.str s ≠ lengthKey ∧
      newLength 4294967294 4294967294 = 4294967295 ∧
      newLength 4294967295 4294967295 = 4294967295 ∧
      lengthAfter (2^32) = 4294967295 :=
  ⟨classification (i := 4294967295) format,not_length format,rfl,rfl,rfl⟩

/-- At the first binary64 collision, choose the same permitted spelling
twice. The second ordinary definition replaces the first while preserving
an already saturated length. -/
theorem first_duplicate (v w : Value) (found : h.objects o = some c)
    (ready : Ready c (2^32-1)) (r : Realm) :
    ∃ s mid final a b,
      Ordinary.arrayIndex (.str s) = none ∧
      appendValue (ecmaDispatch r) o (2^53) v h mid (.ok ()) ∧
      appendValue (ecmaDispatch r) o (2^53+1) w mid final (.ok ()) ∧
      mid.objects o = some a ∧ a.base.own (.str s) = some (data v) ∧
      final.objects o = some b ∧ b.base.own (.str s) = some (data w) ∧
      Ready b (2^32-1) := by
  have collision : Number.ofInt (↑(2^53+1 : Nat)) = Number.ofInt (↑(2^53 : Nat)) := by
    decide +kernel
  obtain ⟨s,first⟩ := Number.ToString.total (Number.ofInt (↑(2^53 : Nat))) decimal
  have second : Number.ToString (Number.ofInt (↑(2^53+1 : Nat))) decimal s := by
    rw [collision]
    exact first
  have arrays := TemplateAudit.ecma r {} {} none
  have one := (append_iff arrays found ready _ v).mpr ⟨s,first,rfl,rfl⟩
  obtain ⟨next,oneKey,_⟩ := overwrite ready (by decide : 2^32-1 ≤ 2^53) first v
  have fresh := Heap.get_set h o (install c (2^32-1) (2^53) (.str s) v)
  have two := (append_iff arrays fresh next _ w).mpr ⟨s,second,rfl,rfl⟩
  obtain ⟨last,twoKey,_⟩ := overwrite next (by decide : 2^32-1 ≤ 2^53+1) second w
  exact ⟨_,_,_,_,_,classification first,one,two,fresh,oneKey,Heap.get_set ..,twoKey,last⟩

/-- At and above the top midpoint every index uses the same key. -/
theorem overflow {i : Nat} (huge : 2^1024 - 2^970 ≤ i) (s : JSString) :
    Number.ToString (Number.ofInt i) decimal s ↔ s = lit "Infinity" := by
  have atTop : Number.ofInt i = .inf false := by
    simp only [Number.ofInt, Int.natAbs_natCast,
      decide_false, Int.not_lt.mpr (Int.natCast_nonneg i)]
    apply (Number.roundTicks_inf_iff _ _ _ _).mpr
    exact Nat.le_trans (by decide +kernel)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right Number.scale huge))
  rw [atTop]
  exact ⟨fun h => Subtype.ext h,fun e => by cases e; rfl⟩

theorem same_iterator {δ : Dispatch} {pos next : Position} {mid : Heap}
    (trace : Prefix δ r o h pos next mid) : next.1 = pos.1 := by
  induction trace with
  | startAt => rfl
  | advance _ _ _ _ ih => exact ih

theorem exhausted_frame (δ : Dispatch) (it : IteratorRecord) :
    Unchanged δ r o h (it.finish,0) := by
  intro it' _ _ _ _ trace pending _
  have eq : it' = it.finish := same_iterator trace
  rw [eq] at pending
  contradiction


theorem exhausted_collect (it : IteratorRecord) {start : Heap}
    (created : Runs (ecmaDispatch r) start (arrayCreate r 0) h (.ok o)) :
    Runs (ecmaDispatch r) h (Destructuring.collectRest r it.finish o) h
      (.ok (it.finish,.ok ())) := by
  have frame : Unchanged (ecmaDispatch r) r o h (it.finish,0) := exhausted_frame _ it
  have proof : History (ecmaDispatch r) r o (it.finish,0) h h (.ok (it.finish,.ok ())) [] :=
    .finished rfl
  have live : h.objects o = some (ArrayInstances.initial r 0) := by
    rw [ArrayInstances.create_iff,ite_eq_left (by decide : 0 < 2^32)] at created
    obtain ⟨_,_,rfl,eq⟩ := created
    cases eq
    exact Heap.get_set ..
  obtain ⟨b,found,shape⟩ := proof.array (TemplateAudit.ecma r {} {} none) frame live
  exact (ecma_collect r {} {} none created frame).mpr ⟨[],_,b,proof,rfl,found,shape⟩

end Checks.DestructuringAudit.Fresh
