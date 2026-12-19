module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.Bridge

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.AnnexMixed.AllModes
open Grammar Mixed
set_option maxRecDepth 4096

/-- Both Pattern goal families. ECMAScript checks the simultaneous u
and v case separately from duplicate or unsupported flag letters. -/
structure Allowed (flags : JSString) : Prop where
  valid : validFlags flags = true
  distinct : ¬(flags.val.contains 117 && flags.val.contains 118) = true

variable {src flags : JSString} {node : Node} {annex : Bool}

theorem split (h : Allowed flags) (a : Bool) :
    Mixed.Flags a flags ∨ (a = true ∧ AnnexMixed.Flags flags) := by
  by_cases main : (a && !(flags.val.contains 117 || flags.val.contains 118)) = false
  · exact .inl ⟨h.valid,h.distinct,main⟩
  have yes : (a && !(flags.val.contains 117 || flags.val.contains 118)) = true := by
    cases e : (a && !(flags.val.contains 117 || flags.val.contains 118))
    · exact False.elim (main e)
    · rfl
  obtain ⟨enabled,off⟩ := Bool.and_eq_true_iff.mp yes
  rw [Bool.not_eq_true'] at off
  obtain ⟨noU,noV⟩ := Bool.or_eq_false_iff.mp off
  exact .inr ⟨enabled,h.valid,noU,noV⟩

theorem reader (h : Allowed flags) (a : Bool) (ok : Admits src.val) (budget : Nat) :
    ∃ tree, (totalParsePattern a src flags budget).val = some tree ∧ Ready ⟨src,flags,tree,a⟩ := by
  rcases split h a with main|⟨rfl,legacy⟩
  · exact Mixed.reader main ok budget
  · exact AnnexMixed.reader legacy ok budget

theorem chosen (h : Allowed flags) (ok : Admits src.val)
    (parsed : Escape.parses ⟨src,flags,node,annex⟩ src node) (ne : src.val ≠ [])
    (size : (src.val.flatMap emit).length < 2^53) (budget : Nat) :
    (displayOrCompact ⟨src,flags,node,annex⟩ budget).map Subtype.val = some (Mixed.escaped src size) := by
  apply displayOrCompact_of_display
  rcases split h annex with main|⟨rfl,legacy⟩
  · exact Mixed.chosen main ok parsed ne size budget
  · exact AnnexMixed.chosen legacy ok parsed ne size budget

/-- The two independent parsers and the regular expression matcher all
agree with the spelling returned by the executable policy. This covers
Unicode modes, main BMP, and Annex B BMP. -/
theorem displayed (h : Allowed flags) (a : Bool) (ok : Admits src.val) (ne : src.val ≠ [])
    (size : (src.val.flatMap emit).length < 2^53) (readBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern a src flags readBudget).val = some tree ∧
      let slots := Slots.mk src flags tree a
      let out := Mixed.escaped src size
      (displayOrCompact slots displayBudget).map Subtype.val = some out ∧
      ∃ d : Parse {} .RegularExpressionLiteral []
          (input ([47] ++ UTF16.stringToCodePoints out ++ [47] ++ UTF16.stringToCodePoints flags)),
        isValidRegularExpressionLiteral a (root d) ∧
        (root d).regExpLiteral = some (out,flags) ∧
        ∃ candidate, literalPattern a (UTF16.stringToCodePoints out)
            (UTF16.stringToCodePoints flags) (some candidate) ∧
          captureNames candidate = captureNames tree ∧
          ∀ inputString i, matchAt slots inputString i =
            matchAt {slots with source := out,pattern := candidate} inputString i := by
  obtain ⟨tree,eq,valid⟩ := reader h a ok readBudget
  have selected := chosen h ok valid.parsed ne size displayBudget
  refine ⟨tree,eq,selected,displayed_literal (slots := ⟨src,flags,tree,a⟩) (out := Mixed.escaped src size) ?_⟩
  obtain ⟨out,_,same⟩ := Option.map_eq_some_iff.mp selected
  exact same ▸ out.property

theorem complete (h : Allowed flags) (a : Bool) (ok : Admits src.val)
    (size : (src.val.flatMap emit).length < 2^53) (readBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern a src flags readBudget).val = some tree ∧
      (displayOrCompact ⟨src,flags,tree,a⟩ displayBudget).isSome = true := by
  obtain ⟨tree,eq,valid⟩ := reader h a ok readBudget
  refine ⟨tree,eq,?_⟩
  by_cases empty : src.val = []
  · have pass := (displayPattern_empty ⟨src,flags,tree,a⟩ displayBudget (Subtype.ext empty)).mpr valid
    exact (displayOrCompact_iff ..).mpr ⟨valid,.inl ((displayPattern_iff ..).mp pass).2⟩
  · have pass := chosen h ok valid.parsed empty size displayBudget
    exact Option.isSome_map (f := Subtype.val) |>.symm.trans (by rw [pass];rfl)

/-- No reliance on one selected derivation, even when cached and fresh
displays originate in different implementations of the optional annex. -/
theorem replay {other : Node} {annex' : Bool}
    (h : Allowed flags) (ok : Admits src.val) (ne : src.val ≠ [])
    (size : (src.val.flatMap emit).length < 2^53)
    (parsed : Escape.parses ⟨src,flags,node,annex⟩ src node)
    (parsed' : Escape.parses ⟨src,flags,other,annex'⟩ src other)
    (budget next : Nat) {s : JSString}
    (found : (displayOrCompact ⟨src,flags,node,annex⟩ budget).map Subtype.val = some s) :
    (displayOrCompact ⟨src,flags,other,annex'⟩ next (some s)).map Subtype.val = some s := by
  have same := (chosen h ok parsed' ne size budget).trans ((chosen h ok parsed ne size budget).symm.trans found)
  exact displayOrCompact_reuse _ _ _ same

end Ecma262.RegExp.Reader.Respell.AnnexMixed.AllModes
