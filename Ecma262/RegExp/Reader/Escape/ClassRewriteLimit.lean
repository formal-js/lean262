module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteTight

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay EscapedRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

open Respell.AnnexMixed.AllModes

namespace Boundary

variable {a : Bool} {flags : JSString} {tree : Node} {fits : 2*n+2 < 2^53}

private theorem form (yes : Allowed flags) (read : Ready ⟨original n fits,flags,tree,a⟩) :
    shape a tree = some (Mixed.sequence ((Alternating.pairs n).map UTF16.single ++ [8232,8232])) := by
  rw [← original_points n fits flags]
  have ok : Admits (original n fits).val := allowed n
  rcases AnnexMixed.AllModes.split yes a with main|⟨rfl,legacy⟩
  · exact (Mixed.represented main ok read.parsed).shape_eq
  exact (AnnexMixed.represented legacy ok read.parsed).shape_eq

theorem obstruction (yes : Allowed flags) (read : Ready ⟨original n fits,flags,tree,a⟩)
    (large : 2^53 ≤ 12*n+9) (budget : Nat) :
    display ⟨original n fits,flags,tree,a⟩ budget = none := by
  have pos : 0 < n := by omega
  have rep := form yes read
  have ok : Admits (original n fits).val := allowed n
  have varied : Nonuniform (original n fits).val := mixed pos
  have overflow : ¬((original n fits).val.flatMap emit).length < 2^53 := by
    change ¬ ((points n).flatMap emit).length < _
    rw [escaped];omega
  have first : displayOrCompact ⟨original n fits,flags,tree,a⟩ budget = none := by
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro answer found
    have pass : (displayOrCompact ⟨original n fits,flags,tree,a⟩ budget).isSome = true := by
      rw [show displayOrCompact ⟨original n fits,flags,tree,a⟩ budget = some answer from found]; rfl
    obtain ⟨_,old|⟨rs,s,eq,suggested,_⟩⟩ := (displayOrCompact_iff ..).mp pass
    · have enough := (displayPattern_iff _ budget _).mpr ⟨read,old⟩
      rcases AnnexMixed.AllModes.split yes a with main|⟨rfl,legacy⟩
      · exact overflow (((Mixed.boundary main ok varied budget).mp enough).2)
      exact overflow ((AnnexMixed.boundary legacy ok varied read budget).mp enough)
    · change Segments.table a tree = some rs at eq
      rw [Segments.table,rep] at eq
      change Segments.collect _ [] = some rs at eq
      have same : pieces n = rs := Option.some.inj ((as_runs n).symm.trans eq)
      subst rs
      change Segments.compact (pieces n) = some s at suggested
      rw [no_runs large] at suggested;contradiction
  have plain : Periodic.plain a tree = some (word n) := by
    rw [Periodic.plain,rep];exact as_word n
  have last : Periodic.propose ⟨original n fits,flags,tree,a⟩ none = none := by
    change (Periodic.plain a tree).bind Periodic.compact = none
    rw [plain,Option.bind_some,Periodic.compact,aperiodic pos];rfl
  rw [display,first]
  change Periodic.fallback _ _ _ = _
  rw [Periodic.fallback,last]

/-- A successful parse exactly one unit above the uniform bound.
A final double LINE SEPARATOR makes the word aperiodic. Its only
nontrivial run saves three units, leaving an overflow of one.
The result excludes this implementation's proposals only. -/
theorem sharp (yes : Allowed flags) (a : Bool) (budget : Nat) :
    ∃ src tree, src.val.length = (2^53-1)/6 + 1 ∧
      (totalParsePattern a src flags budget).val = some tree ∧
      Ready ⟨src,flags,tree,a⟩ ∧ ∀ next, display ⟨src,flags,tree,a⟩ next = none := by
  have general (n : Nat) (fits : 2*n+2 < 2^53) (large : 2^53 ≤ 12*n+9)
      (size : 2*n+2 = (2^53-1)/6 + 1) :
      ∃ src tree, src.val.length = (2^53-1)/6 + 1 ∧
        (totalParsePattern a src flags budget).val = some tree ∧
        Ready ⟨src,flags,tree,a⟩ ∧ ∀ next, display ⟨src,flags,tree,a⟩ next = none := by
    obtain ⟨t,accepted,read⟩ :=
      AnnexMixed.AllModes.reader (src := original n fits) yes a (allowed n) budget
    exact ⟨_,_,(units n).trans size,accepted,read,obstruction yes read large⟩
  exact general 750599937895082 (by decide) (by decide) (by decide)

end Boundary

end Ecma262.RegExp.Reader.ClassRewrite
