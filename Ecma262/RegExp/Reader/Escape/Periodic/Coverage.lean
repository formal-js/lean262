module

public import Ecma262.RegExp.Reader.Escape.Periodic.Source

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic
open Grammar Mixed.Alternating AnnexMixed.AllModes
set_option maxRecDepth 4096

def ReadGroup (n : Nat) (a : Bool) (flags : JSString) : Prop :=
  ∃ tree, ParsePattern a (pairPoints n) (flags.val.contains 117) (flags.val.contains 118)
      (some tree) ∧
    countLeftCapturingParensWithin tree = 0 ∧ captureNames tree = some [] ∧
    shape a tree = some (.sequence .empty
      (.quantified (.modified [] [] (Mixed.sequence [8232,8233])) (some 0)
       (some ⟨n,some n,true⟩) 0))

variable {flags : JSString} {tree : Node} {a : Bool} {n : Nat} {h : 2*n < 2^53}

theorem parsed_spelling (small : n < 2^53) :
    Mixed.points (pairOutput n small) flags = pairPoints n := by
  unfold Mixed.points text
  split
  · exact pair_scan n small
  · exact pair_points n small

theorem safe (allowed : Allowed flags) (read : Ready ⟨inputPairs n h,flags,tree,a⟩)
    (printed : ReadGroup n a flags) (pos : 0 < n) :
    Certified ⟨inputPairs n h,flags,tree,a⟩ (pairOutput n (by omega)) := by
  obtain ⟨word,count,groups⟩ := source_shape allowed read
  obtain ⟨candidate,parsed,num,names,form⟩ := printed
  refine ⟨read,pair_literal_flags _ _ allowed.valid,_,word,candidate,?_,?_,
    count.trans num.symm,groups.trans names.symm⟩
  · change ParsePattern a (Mixed.points _ flags) _ _ _
    rw [parsed_spelling]
    exact parsed
  · change expanded a _ candidate = _
    rw [expanded,form,Option.bind_some]
    have ok : (some n : Option Nat) = some n ∧ 0 < n ∧ 0 < [8232,8233].length ∧
        n * [8232,8233].length = (copies [8232,8233] n).length :=
      ⟨rfl,pos,by decide,(copies_length ..).symm⟩
    change (if (some n : Option Nat) = some n ∧ 0 < n ∧ 0 < [8232,8233].length ∧
        n * [8232,8233].length = (copies [8232,8233] n).length then
        some (copies [8232,8233] n) else none) = _
    rw [ite_eq_left ok]

theorem rescue (allowed : Allowed flags) (read : Ready ⟨inputPairs n h,flags,tree,a⟩)
    (printed : ReadGroup n a flags) (tooLong : 2^53 ≤ 12*n) (budget : Nat) :
    (display ⟨inputPairs n h,flags,tree,a⟩ budget).map Subtype.val =
      some (pairOutput n (by omega)) := by
  refine display_iff.mpr (.inr ⟨earlier_limit allowed read tooLong budget,?_,
    safe allowed read printed (by omega)⟩)
  change (plain a tree).bind compact = _
  rw [(source_shape allowed read).1,Option.bind_some,pair_proposal _ (by omega) (by omega)]

/-- Every admissible length, including zero. Old answers are preserved
where either of the previous spelling strategies succeeds. -/
theorem available (allowed : Allowed flags) (read : Ready ⟨inputPairs n h,flags,tree,a⟩)
    (printed : ReadGroup n a flags) (budget : Nat) :
    (display ⟨inputPairs n h,flags,tree,a⟩ budget).isSome = true := by
  by_cases small : 12*n < 2^53
  · by_cases empty : n = 0
    · subst n
      have localAnswer : (displayPattern ⟨inputPairs 0 h,flags,tree,a⟩ budget).isSome = true :=
        (displayPattern_empty _ budget rfl).mpr read
      have old := (displayOrCompact_iff _ budget none).mpr
        ⟨read,.inl ((displayPattern_iff ..).mp localAnswer).2⟩
      rw [display_preserves old]; exact old
    · have size : ((inputPairs n h).val.flatMap Mixed.emit).length < 2^53 := by
        change ((pairs n).flatMap Mixed.emit).length < 2^53
        rw [escaped_length];exact small
      have nonempty : (inputPairs n h).val ≠ [] := (nonuniform (n := n) (by omega)).ne
      have old := chosen allowed (admitted n) read.parsed nonempty size budget
      have ready := Option.isSome_map (f := Subtype.val) |>.symm.trans (by rw [old])
      rw [display_preserves ready]; exact ready
  · rw [← Option.isSome_map (f := Subtype.val),rescue allowed read printed (by omega)]
    rfl


private theorem lift_old {slots : Slots} {s} {budget : Nat}
    (yes : (displayOrCompact slots budget).map Subtype.val = some s) :
    (display slots budget).map Subtype.val = some s := display_iff.mpr (.inl yes)

private theorem empty {h : 2*0 < 2^53} [Decidable (Escape.literal JSString.empty flags)] (ok : Ready ⟨inputPairs 0 h,flags,tree,a⟩) (budget : Nat) :
    (display ⟨inputPairs 0 h,flags,tree,a⟩ budget).map Subtype.val =
      some (if _ : Escape.literal JSString.empty flags then JSString.empty else emptyGroup) := by
  apply lift_old
  apply displayOrCompact_of_display
  split
  · rename_i pass
    exact Mixed.pick_first ok pass budget
  · rename_i denied
    exact Mixed.pick_second ok (tail := []) rfl denied (canDisplay_empty ok rfl) budget

theorem consistency {other : Node} {b : Bool}
    (allowed : Allowed flags) (read : Ready ⟨inputPairs n h,flags,tree,a⟩)
    (read' : Ready ⟨inputPairs n h,flags,other,b⟩)
    (p : ReadGroup n a flags) (q : ReadGroup n b flags) (budget next : Nat) :
    (display ⟨inputPairs n h,flags,tree,a⟩ budget).map Subtype.val =
      (display ⟨inputPairs n h,flags,other,b⟩ next).map Subtype.val := by
  by_cases zero : n = 0
  · subst n
    classical
    exact (empty read budget).trans (empty read' next).symm
  by_cases small : 12*n < 2^53
  · have size : ((inputPairs n h).val.flatMap Mixed.emit).length < 2^53 := by
      change ((pairs n).flatMap Mixed.emit).length < 2^53
      rw [escaped_length];exact small
    have ne : (inputPairs n h).val ≠ [] := (nonuniform (n := n) (by omega)).ne
    exact (lift_old (chosen allowed (admitted n) read.parsed ne size budget)).trans
      (lift_old (chosen allowed (admitted n) read'.parsed ne size next)).symm
  · exact (rescue allowed read p (by omega) budget).trans
      (rescue allowed read' q (by omega) next).symm

end Ecma262.RegExp.Reader.Respell.Periodic
