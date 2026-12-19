module

public import Ecma262.RegExp.Reader.Escape.Periodic.Display
public import Ecma262.RegExp.Reader.Escape.Periodic.Literal
public import Ecma262.RegExp.Reader.Escape.AnnexMixed.AllModes

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic
open Grammar Mixed.Alternating AnnexMixed.AllModes
set_option maxRecDepth 4096

def inputPairs (n : Nat) (h : 2*n < 2^53) : JSString := ⟨pairs n,by rw [length];exact h⟩

theorem low (n : Nat) : ∀ u ∈ pairs n, u.val < 55296 := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    intro u mem
    rw [pairs,List.mem_append] at mem
    rcases mem with old|new
    · exact ih u old
    · simp at new; rcases new with rfl|rfl <;> decide

theorem pairs_points (n : Nat) (h : 2*n < 2^53) (flags : JSString) :
    Mixed.points (inputPairs n h) flags = (pairs n).map UTF16.single := by
  unfold Mixed.points text
  split
  · exact scan_low _ (low n)
  · rfl

theorem source_word (n : Nat) (rest : List Nat) :
    collect (Mixed.sequence ((pairs n).map UTF16.single)) rest =
      some (copies [8232,8233] n ++ rest) := by
  induction n generalizing rest with
  | zero => rfl
  | succ n ih =>
    rw [pairs,List.map_append,copies_snoc,List.append_assoc]
    generalize (pairs n).map UTF16.single = xs at ih ⊢
    have snoc : xs ++ [UTF16.single 8232,UTF16.single 8233] =
        (xs ++ [UTF16.single 8232]) ++ [UTF16.single 8233] := by simp
    rw [show List.map UTF16.single [8232,8233] =
        [UTF16.single 8232,UTF16.single 8233] from rfl,snoc,Mixed.sequence_snoc,Mixed.sequence_snoc]
    exact ih (8232 :: 8233 :: rest)

theorem input_shape {n : Nat} {h : 2*n < 2^53} {flags : JSString} {a : Bool} {tree : Node}
    (allowed : Allowed flags) (read : Ready ⟨inputPairs n h,flags,tree,a⟩) :
    shape a tree = some (Mixed.sequence (Mixed.points (inputPairs n h) flags)) ∧
    countLeftCapturingParensWithin tree = 0 ∧ captureNames tree = some [] := by
  have ok : Mixed.Admits (inputPairs n h).val := admitted n
  rcases AnnexMixed.AllModes.split allowed a with main|⟨rfl,legacy⟩
  · have rep := Mixed.represented main ok read.parsed
    exact ⟨rep.shape_eq,rep.counted,rep.no_names⟩
  · have rep := AnnexMixed.represented legacy ok read.parsed
    exact ⟨rep.shape_eq,rep.counted,rep.names⟩

theorem source_shape {n : Nat} {h : 2*n < 2^53} {flags : JSString} {a : Bool} {tree : Node}
    (allowed : Allowed flags) (read : Ready ⟨inputPairs n h,flags,tree,a⟩) :
    plain a tree = some (copies [8232,8233] n) ∧
    countLeftCapturingParensWithin tree = 0 ∧ captureNames tree = some [] := by
  have rep := input_shape allowed read
  refine ⟨?_,rep.2⟩
  rw [plain,rep.1,pairs_points,Option.bind_some,source_word,List.append_nil]

theorem pair_proposal (n : Nat) (many : 2 ≤ n) (small : n < 2^53) :
    compact (copies [8232,8233] n) = some (pairOutput n small) := by
  have emit : [8232,8233].mapM Mixed.Segments.letter =
      some [[92,117,50,48,50,56],[92,117,50,48,50,57]] := by decide
  rw [proposal (two (by decide) many) (by omega) emit]
  exact dite_eq_left (pair_fits n small)


theorem earlier_limit {n : Nat} {h : 2*n < 2^53} {flags : JSString} {a : Bool} {tree : Node}
    (allowed : Allowed flags) (read : Ready ⟨inputPairs n h,flags,tree,a⟩)
    (tooLong : 2^53 ≤ 12*n) (budget : Nat) :
    displayOrCompact ⟨inputPairs n h,flags,tree,a⟩ budget = none := by
  have ok : Mixed.Admits (inputPairs n h).val := admitted n
  have varied : Mixed.Nonuniform (inputPairs n h).val := nonuniform (n := n) (by omega)
  have large : ¬ ((inputPairs n h).val.flatMap Mixed.emit).length < 2^53 :=
    Nat.not_lt.mpr ((escaped_length n).symm ▸ tooLong)
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro answer yes
  have pass : (displayOrCompact ⟨inputPairs n h,flags,tree,a⟩ budget).isSome = true := by
    rw [show displayOrCompact ⟨inputPairs n h,flags,tree,a⟩ budget = some answer from yes]; rfl
  obtain ⟨_,old|⟨rs,s,eq,suggested,_⟩⟩ := (displayOrCompact_iff ..).mp pass
  · have enough := (displayPattern_iff _ budget _).mpr ⟨read,old⟩
    rcases AnnexMixed.AllModes.split allowed a with main|⟨rfl,legacy⟩
    · exact large (((Mixed.boundary main ok varied budget).mp enough).2)
    · exact large ((AnnexMixed.boundary legacy ok varied read budget).mp enough)
  · have rep := (input_shape allowed read).1
    rw [pairs_points] at rep
    change Mixed.Segments.table a tree = some rs at eq
    rw [Mixed.Segments.table,rep] at eq
    change Mixed.Segments.collect _ [] = some rs at eq
    have same : runs n = rs := Option.some.inj ((accumulated n 0).symm.trans eq)
    subst rs
    change Mixed.Segments.compact (runs n) = some s at suggested
    rw [no_shortening tooLong] at suggested
    contradiction

end Ecma262.RegExp.Reader.Respell.Periodic
