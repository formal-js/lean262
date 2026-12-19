module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.Inverse
public import Ecma262.RegExp.Reader.Escape.Mixed.Fallback

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.AnnexMixed
open Grammar PatternGrammar
open Mixed (sequence Admits points emit)
set_option maxRecDepth 4096

structure Flags (flags : JSString) : Prop where
  valid : validFlags flags = true
  noU : flags.val.contains 117 = false
  noV : flags.val.contains 118 = false

abbrev bmp (src flags : JSString) (tree : Node) : Slots := ⟨src,flags,tree,true⟩

variable {src flags : JSString} {node : Node}

theorem Flags.mode (h : Flags flags) : modeOf flags = .bmp := by
  rw [modeOf,h.noV,h.noU];rfl

theorem Represents.shape_eq {s : Shape} (rep : Represents node s) :
    shape true node = some s := rep.meaning node []

theorem represented (h : Flags flags) (ok : Admits src.val)
    (parsed : Escape.parses (bmp src flags node) src node) :
    Represents node (sequence (points src flags)) := by
  change success true (points src flags) (flags.val.contains 117) (flags.val.contains 118) node at parsed
  rw [h.noU,h.noV] at parsed
  exact (Inverse.first_pass (Mixed.simple_points ok _) parsed).2

theorem initialized (h : Flags flags) (ok : Admits src.val)
    (parsed : Escape.parses (bmp src flags node) src node) : Ready (bmp src flags node) := by
  have rep := represented h ok parsed
  refine ⟨h.valid,parsed,?_,[],rep.names⟩
  obtain ⟨fn,pass⟩ := Mixed.compiler_sequence (bmp src flags node).record _ (Mixed.fits src flags)
  obtain ⟨entry,_,eq⟩ := Option.map_eq_some_iff.mp rep.shape_eq
  refine ⟨compilePattern (bmp src flags node).record fn,?_⟩
  change compile node true (bmp src flags node).record = _
  rw [compile,compileSubpattern,entry.property,eq,pass];rfl

theorem reader (h : Flags flags) (ok : Admits src.val) (budget : Nat) :
    ∃ tree, (totalParsePattern true src flags budget).val = some tree ∧ Ready (bmp src flags tree) := by
  match totalParsePattern true src flags budget with
  | ⟨none,no⟩ =>
    obtain ⟨tree,pass,_⟩ := plain_success (Mixed.simple_points ok (hasEitherUnicodeFlag (modeOf flags)))
    rw [h.noU,h.noV] at no
    exact False.elim (no ⟨tree,pass⟩)
  | ⟨some tree,p⟩ => exact ⟨tree,rfl,initialized h ok p⟩

theorem can_display (h : Flags flags) (ok : Admits src.val)
    (parsed : Escape.parses (bmp src flags node) src node) (ne : src.val ≠ []) (size) :
    CanDisplay (bmp src flags node) (Mixed.escaped src size) := by
  have rep := represented h ok parsed
  obtain ⟨candidate,pass,result⟩ :=
    escaped_success (Mixed.simple_points ok (hasEitherUnicodeFlag (modeOf flags)))
  refine ⟨Mixed.lexical ok ne size h.valid,candidate,?_,?_⟩
  · change success true (points (Mixed.escaped src size) flags) (flags.val.contains 117)
      (flags.val.contains 118) candidate
    rw [points,Mixed.text_escape,h.noU,h.noV]
    exact pass
  · refine .inr (.inr ⟨rep.counted.trans result.counted.symm,rep.names.trans result.names.symm,.inl ?_⟩)
    change (shape true node).isSome = true ∧ shape true node = shape true candidate
    rw [rep.shape_eq,result.shape_eq];exact ⟨rfl,rfl⟩

theorem certified (h : Flags flags) (ok : Admits src.val)
    (parsed : Escape.parses (bmp src flags node) src node) (ne : src.val ≠ []) (size) :
    EscapePattern (bmp src flags node) (Mixed.escaped src size) :=
  (can_display h ok parsed ne size).sound (initialized h ok parsed)

/-- Every successful BMP parse, including any parse returned by the
reader, gets exactly the pointwise spelling if it fits in a String. -/
theorem chosen (h : Flags flags) (ok : Admits src.val)
    (parsed : Escape.parses (bmp src flags node) src node) (ne : src.val ≠ []) (size) (budget : Nat) :
    (displayPattern (bmp src flags node) budget).map Subtype.val = some (Mixed.escaped src size) := by
  have valid := initialized h ok parsed
  by_cases lex : Escape.literal src flags
  · rw [Mixed.pick_first valid lex]
    exact congrArg some (Subtype.ext (Mixed.Printed.unchanged h.valid ok lex).symm)
  obtain ⟨_,eq⟩ := Mixed.position ok ne size
  exact Mixed.pick_second valid eq lex (can_display h ok parsed ne size) budget

theorem actual (h : Flags flags) (ok : Admits src.val) (ne : src.val ≠ [])
    (size : (src.val.flatMap emit).length < 2^53) (readBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern true src flags readBudget).val = some tree ∧
      Ready (bmp src flags tree) ∧
      (displayOrCompact (bmp src flags tree) displayBudget).map Subtype.val =
        some (Mixed.escaped src size) := by
  obtain ⟨tree,eq,valid⟩ := reader h ok readBudget
  exact ⟨tree,eq,valid,displayOrCompact_of_display (chosen h ok valid.parsed ne size _)⟩

theorem complete (h : Flags flags) (ok : Admits src.val)
    (size : (src.val.flatMap emit).length < 2^53) (readBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern true src flags readBudget).val = some tree ∧
      (displayOrCompact (bmp src flags tree) displayBudget).isSome = true := by
  by_cases empty : src.val = []
  · obtain ⟨tree,eq,valid⟩ := reader h ok readBudget
    have pass := (displayPattern_empty (bmp src flags tree) displayBudget (Subtype.ext empty)).mpr valid
    exact ⟨tree,eq,(displayOrCompact_iff ..).mpr ⟨valid,.inl ((displayPattern_iff ..).mp pass).2⟩⟩
  · obtain ⟨tree,eq,valid,answer⟩ := actual h ok empty size readBudget displayBudget
    exact ⟨tree,eq,Option.isSome_map (f := Subtype.val) |>.symm.trans (by rw [answer];rfl)⟩

end Ecma262.RegExp.Reader.Respell.AnnexMixed
