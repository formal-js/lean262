module

public import Ecma262.RegExp.Reader.Escape.Quantified

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Slashes
open Grammar PatternGrammar DecimalTree

private theorem chain_count (n : Nat) : Runs.count 47 (chain n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,Runs.count,ih]; rfl

/-- A fixed-width literal atom, no captures, and an exact quantifier.
The compiled shape proof compares the quantified matcher with the
left-recursive sequence whose length is the original source length. -/
theorem compact_admissible (n : Nat) (h : n < 2^53) (pos : 0 < n) :
    CanDisplay (originalSlots n h) (compact n h) := by
  obtain ⟨ns,good,d,order,matchTree⟩ := tree _ (numeral_ok n).1
  have wholeClean := clean good
  refine ⟨Printable.lexical (by rw [compact_scan];exact compact_printable (numeral_ok n).1) rfl,
    whole (numeral n) ns,?_,.inr (.inr ⟨(count false n).trans wholeClean.count.symm,?_,.inr ?_⟩)⟩
  · change ParsePattern false ((compact n h).val.map UTF16.single) false false (some _)
    rw [compact_points]
    exact ⟨0,d,ordered_recursively d order,matchTree,wholeClean.count.symm,valid_compact wholeClean⟩
  · change captureNames (pattern false n) = _
    rw [captureNames,captureNames,names,group_names wholeClean]
    rfl
  · have first : (originalSlots n h).source.val.headD 0 = 47 := by
      change (units false n).headD 0 = 47
      cases n with
      | zero => contradiction
      | succ n => rw [step]; rfl
    have size : (originalSlots n h).source.val.length = n := unit_length false n
    rw [first,size]
    refine ⟨?_,compact_count n ns⟩
    change (shape false (pattern false n)).bind (Runs.count 47) = _
    rw [shape_eq]
    exact chain_count n

/-- With the exact-count fallback every representable source in this
family can be displayed at every initial chart budget. The quantified
spelling is returned only if the prior suggestions fail. -/
theorem coverage (n : Nat) (h : n < 2^53) (fastFuel : Nat) :
    (displayPattern (originalSlots n h) fastFuel).isSome = true := by
  by_cases pos : 0 < n
  · exact (displayPattern_iff ..).mpr ⟨available n h,compact n h,
      List.mem_append_right _ (suggested n h pos),compact_admissible n h pos⟩
  · have eq : n = 0 := by omega
    subst n
    exact (displayPattern_empty _ _ rfl).mpr (available 0 h)

/-- Above the pointwise ceiling a fresh display must return the short
spelling itself. The output has at most twenty code units. -/
theorem above_ceiling (n : Nat) (h : n < 2^53) (large : 2^53 ≤ 2*n) (fastFuel : Nat) :
    (displayPattern (originalSlots n h) fastFuel).map Subtype.val = some (compact n h) ∧
      (compact n h).val.length ≤ 20 := by
  have length : (compact n h).val.length ≤ 20 := by
    have upper : n < decimal.val ^ 16 := Nat.lt_of_lt_of_le h (by decide)
    have bound := Number.Rendering.digits_length_le decimal n 16 (by decide) upper
    change (([92,47] : Units) ++ [123] ++ digits decimal n ++ [125]).length ≤ _
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  refine ⟨?_,length⟩
  have member := suggested n h (by omega)
  have unique : ∀ s ∈ compressed (source n h), s = compact n h := by
    simp only [compressed] at member ⊢
    split at member
    · rename_i yes
      rw [ite_eq_left yes]
      intro s hs
      exact Option.some.inj ((Option.mem_toList.mp hs).symm.trans (Option.mem_toList.mp member))
    · contradiction
  have success := coverage n h fastFuel
  unfold displayPattern at success ⊢
  split at success
  · rename_i s proof found
    rcases List.mem_append.mp proof.1 with mem|mem
    · exact False.elim (Nat.not_lt.mpr large ((pointwise_coverage n h).mp ⟨s,mem,proof.2.2⟩))
    · exact congrArg some (unique s mem)
  · contradiction

end Ecma262.RegExp.Reader.Respell.Slashes
