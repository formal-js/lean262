module

public import Ecma262.Runtime.BigIntAudit.Instances
public import Ecma262.Runtime.BigIntAudit.Order

@[expose] public section

namespace Ecma262.Runtime.BigIntAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {fn err o : ObjectId}
  {op : Method} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv value bits radix : Value} {w : Nat} {z : Int} {base : Radix}


open ReferenceRecords

theorem Positional.length_iff {n : Nat} {us : Units} (pos : Positional base n us)
    (k : Nat) (positive : 0 < k) : us.length ≤ k ↔ n < base.val ^ k := by
  have bound := base.property
  induction pos generalizing k with
  | one small _ =>
    have enough := Nat.pow_le_pow_right (show 0 < base.val by omega) positive
    rw [Nat.pow_one] at enough
    simp only [List.length_cons,List.length_nil]
    omega
  | @more n us d u before nz small unitAt ih =>
    rcases k with _|k
    · contradiction
    rw [List.length_append,List.length_cons,List.length_nil,Nat.add_le_add_iff_right,Nat.pow_succ]
    cases k with
    | zero =>
      have p := Nat.mul_le_mul_right base.val nz
      have ne : 0 < us.length := by cases before <;> simp
      rw [Nat.one_mul] at p
      rw [Nat.pow_zero,Nat.one_mul]
      omega
    | succ k =>
      apply Iff.trans (ih (k+1) (Nat.succ_pos k))
      constructor
      · intro lt
        have enough := Nat.mul_le_mul_right base.val lt
        rw [Nat.succ_mul] at enough
        omega
      · intro lt
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right ..) lt)

theorem length_iff (z : Int) (base : Radix) (k : Nat) (positive : 2 ≤ k) :
    (BigInt.render z base).length ≤ k ↔
      z.natAbs < base.val ^ (k - if z < 0 then 1 else 0) := by
  rw [← (canonical base z.natAbs).length_iff _ (by split <;> omega)]
  simp only [BigInt.render,List.length_append]
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem representable (z : Int) (base : Radix) :
    (∃ s, Signed z base s) ↔ (BigInt.render z base).length < 2^53 := by
  constructor
  · rintro ⟨s,valid⟩
    have eq : s.val = _ := spelling.mpr valid
    rw [← eq]; exact s.property
  · intro bound
    exact ⟨⟨_,bound⟩,spelling.mp rfl⟩

/-- Exact normal form for any radix which converts without effects to b.
Includes undefined and all valid Number radices. -/
theorem Link.render_iff (link : Link r h .toString fn)
    (rad : Prototype.radixEffect (ecmaDispatch caller opts host policy) r (argument args 0) =
      success base) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.bigint z) args)
      final (.ok value) ↔ final = h ∧ ∃ s, Signed z base s ∧ value = .string s := by
  rw [link.observed_iff]
  simp only [observed,effect,Prototype.normal,Prototype.Branded,rad,success]
  constructor
  · rintro ⟨_,⟨_,_,_,eq,⟨rfl,q⟩,valid,rfl⟩,back⟩
    cases q
    simp only [Value.bigint.injEq,reduceCtorEq,false_and,exists_false,or_false] at eq
    subst z
    exact ⟨back,_,valid,rfl⟩
  · rintro ⟨rfl,s,valid,rfl⟩
    exact ⟨_,⟨_,_,_,.inl rfl,⟨rfl,rfl⟩,valid,rfl⟩,rfl⟩

/-- No implicit overflow error or substitute output is introduced for a
BigInt whose numeral cannot be represented by an ECMAScript String. -/
theorem Link.renderable (link : Link r h .toString fn)
    (rad : Prototype.radixEffect (ecmaDispatch caller opts host policy) r (argument args 0) =
      success base) :
    (∃ final out, Runs (ecmaDispatch caller opts host policy) h
      (call (.object fn) (.bigint z) args) final out) ↔
      (BigInt.render z base).length < 2^53 := by
  rw [← representable]
  constructor
  · rintro ⟨final,e|v,act⟩
    · rw [link.observed_iff] at act
      simp [observed,effect,Prototype.abrupt,Prototype.unbox,rad,success] at act
    · obtain ⟨_,s,ok,_⟩ := (link.render_iff rad).mp act
      exact ⟨_,ok⟩
  · rintro ⟨s,ok⟩
    exact ⟨_,_,(link.render_iff rad).mpr ⟨rfl,s,ok,rfl⟩⟩

end Ecma262.Runtime.BigIntAudit
