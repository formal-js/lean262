module

public import Ecma262.Runtime.ArrayInstances.Execution
public import Ecma262.Runtime.Laws

@[expose] public section

namespace Ecma262.Runtime.ArrayInstances
open Number

variable {δ : Dispatch} {h h' : Heap} {o : ObjectId} {c : Cell} {r : Realm} {d : Descriptor}
set_option exponentiation.threshold 2200

/-- Even for an effectful first conversion, the Number read as a length
by the runtime is exactly the natural number recovered from its low bits. -/
theorem converted {u : Number} (run : Runs δ h (interpret (toUint32 cfg v)) h' (.ok u)) :
    u = ofInt u.toUint32 ∧ u.toUint32 < 2^32 := by
  unfold Ecma262.toUint32 fixedNumber at run
  rw [show @Bind.bind Eval _ _ _ = @Eval.bind _ _ by rfl,interpret_bind,
    Conventions.question_iff] at run
  rcases run with ⟨_,z,_,tail⟩ | ⟨_,_,bad⟩
  · change Runs _ _ (.done (ofInt (toFixedSizeInteger z false 32 _))) _ _ at tail
    cases tail
    have bound : 0 ≤ toFixedSizeInteger z false 32 (by decide) ∧
        toFixedSizeInteger z false 32 (by decide) < 2^32 := by
      cases z with
      | inf => change (0 : Int) ≤ 0 ∧ 0 < (2 : Int)^32; decide
      | finite i =>
        simp only [toFixedSizeInteger,Bool.false_eq_true,false_and, ↓reduceIte]
        exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
    generalize toFixedSizeInteger z false 32 _ = b at bound ⊢
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le bound.1
    rw [uint_length (i := i) (by omega)]
    exact ⟨rfl,by omega⟩
  · cases bad

theorem numeric_uint (cfg : RealmOptions) (z : Number) :
    Ecma262.toUint32 cfg (.number z) = .done (ofInt z.toUint32) := toUint32_number cfg z

theorem canonical_length {n : Nat} (bound : n < 2^32) : (ofInt n).canonical = ofInt n := by
  obtain ⟨m,eq⟩ := Index.representable n (by omega)
  rw [Index.exact_integer eq,canonical]
  by_cases isZero : m = 0
  · subst m; rfl
  simp [Number.isZero,isZero]

/-- Exactly the admissible numeric input values, independently of binary64
bit encodings. Negative zero and positive zero give the same length. -/
theorem valid_number (z : Number) :
    (ofInt z.toUint32).sameValueZero z = true ↔
      z = negZero ∨ ∃ n : Nat, n < 2^32 ∧ z = ofInt n := by
  rw [sameValueZero,canonical_length (n := z.toUint32) z.bits.isLt,sameValue,decide_eq_true_eq]
  constructor
  · intro eq
    by_cases zero : z.isZero = true
    · cases z with
      | finite s m =>
        simp only [isZero,beq_iff_eq] at zero
        subst m
        cases s
        · exact .inr ⟨0,by decide,by decide +kernel⟩
        · exact .inl rfl
      | _ => cases zero
    · rw [canonical,ite_eq_right zero] at eq
      exact .inr ⟨_,z.bits.isLt,eq.symm⟩
  · rintro (rfl | ⟨n,bound,rfl⟩)
    · decide +kernel
    · rw [uint_length bound,canonical_length bound]

theorem set_number_iff (live : h.objects o = some c) (shape : Shape c.base old x)
    (fields : d.fields = .data (some (.number z)) w) :
    Runs δ h (arraySetLength r o c d) h' out ↔
      if (ofInt z.toUint32).sameValueZero z then
        let result := resize c.base old x d z.toUint32 w
        h' = h.set o {c with base := result.2} ∧ out = .ok result.1
      else h' = h ∧ out = .error (.fault .rangeError) := by
  rw [set_length_iff fields,numeric_uint,show toNumber r.options (.number z) = .done z by rfl]
  simp only [interpret,Program.done,done_iff,Except.ok.injEq,
    reduceCtorEq,and_false,false_and,exists_false,or_false]
  have eq : (∃ mid u, (mid = h ∧ u = ofInt z.toUint32) ∧
      ∃ next y, (next = mid ∧ y = z) ∧ AfterConversions next o d w u y h' out) ↔
      AfterConversions h o d w (ofInt z.toUint32) z h' out := by
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,ans⟩; exact ans
    · exact fun ans => ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,ans⟩
  rw [eq]
  split
  next agree =>
    rw [after_known live shape agree,uint_length (i := z.toUint32) z.bits.isLt]
  next disagree =>
    rw [AfterConversions,ite_eq_right disagree]

end Ecma262.Runtime.ArrayInstances
