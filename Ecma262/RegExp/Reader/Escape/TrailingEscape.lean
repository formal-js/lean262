module

public import Ecma262.RegExp.Reader.Escape.TrailingLiteral

@[expose] public section

namespace Ecma262.RegExp.Reader.Trailing
open Grammar PatternGrammar Respell
open Respell.AnnexMixed (Flags bmp)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {xs : Units} {u : Unit16} {s flags : JSString} {tree : Node}

theorem parsed (eq : s.val = xs ++ [92,u]) (h : Flags flags) :
    Escape.parses (bmp s flags tree) s tree ↔
      success true (xs.map UTF16.single ++ [92,UTF16.single u]) false false tree := by
  change success true (text s (hasEitherUnicodeFlag (modeOf flags)))
    (flags.val.contains 117) (flags.val.contains 118) tree ↔ _
  rw [h.mode,h.noU,h.noV]
  change success true (s.val.map UTF16.single) false false tree ↔ _
  rw [eq,List.map_append];rfl

/-- The trailing escape has the same final context as a leading escape.
This includes the case in which c is itself the final term. -/
theorem existsParse (eq : s.val = xs ++ [92,u]) (ok : Ordinary xs) (h : Flags flags) :
    ∃ tree, Escape.parses (bmp s flags tree) s tree := by
  obtain ⟨tree,_,pass,_⟩ :=
    Leading.pattern (constructed (p := UTF16.single u) ok u.isLt)
  exact ⟨tree,(parsed eq h).mpr pass⟩

theorem allParses (eq : s.val = xs ++ [92,u]) (ok : Ordinary xs) (h : Flags flags)
    (pass : Escape.parses (bmp s flags tree) s tree) : Ready (bmp s flags tree) := by
  obtain ⟨shape,meaning,good⟩ := successGood (p := UTF16.single u) ok u.isLt ((parsed eq h).mp pass)
  refine ⟨h.valid,pass,?_,[],meaning.names⟩
  let slots := bmp s flags tree
  change ∃ fn, compile tree true slots.record = some fn
  have mode : modeOf slots.flags = .bmp := h.mode
  generalize slots.record = recd
  generalize modeOf slots.flags = m at mode recd
  subst m
  exact good.pattern meaning recd

theorem reader (eq : s.val = xs ++ [92,u]) (ok : Ordinary xs) (h : Flags flags) (budget : Nat) :
    ∃ tree, (totalParsePattern true s flags budget).val = some tree ∧ Ready (bmp s flags tree) := by
  match totalParsePattern true s flags budget with
  | ⟨none,no⟩ => exact (no (existsParse eq ok h)).elim
  | ⟨some tree,yes⟩ => exact ⟨tree,rfl,allParses eq ok h yes⟩

/-- Whether the specification permits this spelling, independently of
which equivalent spellings the implementation actually considers. -/
theorem permitted {slots : Slots} (eq : slots.source.val = xs ++ [92,u])
    (ok : Ordinary xs) (seen : Visible xs) :
    EscapePattern slots slots.source ↔ Ready slots ∧ Leading.Admissible u := by
  rw [input_iff]
  exact ⟨fun h => ⟨h.1,admissible eq h.2⟩,fun h => ⟨h.1,lexical eq ok seen h.1.flags h.2⟩⟩

/-- Every cache and budget is covered. The deterministic fresh choice
is stronger than the per-literal equivalence in EscapeRegExpPattern. -/
theorem unchanged {slots : Slots} (eq : slots.source.val = xs ++ [92,u])
    (ok : Ordinary xs) (seen : Visible xs) (ready : Ready slots)
    (budget : Nat) (prior : Option JSString) :
    (display slots budget prior).map Subtype.val = some slots.source ↔
      Leading.Admissible u ∧ (prior = none ∨ prior = some slots.source) := by
  constructor
  · intro found
    have pass : EscapePattern slots slots.source := by
      cases h : display slots budget prior with
      | none => rw [h] at found; contradiction
      | some proof =>
        rw [h] at found
        rw [← Option.some.inj found]; exact proof.property
    refine ⟨((permitted eq ok seen).mp pass).2,?_⟩
    cases prior with
    | none => exact .inl rfl
    | some old => exact .inr (congrArg some (display_stable slots budget old found).symm)
  · rintro ⟨legal,cache⟩
    have literal := lexical eq ok seen ready.flags legal
    have fresh := display_iff.mpr (.inl (displayOrCompact_of_display (Mixed.pick_first ready literal budget)))
    rcases cache with rfl|rfl
    · exact fresh
    · exact display_reuse fresh

theorem selected (eq : s.val = xs ++ [92,u]) (ok : Ordinary xs) (seen : Visible xs) (h : Flags flags)
    (parseBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern true s flags parseBudget).val = some tree ∧ Ready (bmp s flags tree) ∧
      ∀ prior, ((display (bmp s flags tree) displayBudget prior).map Subtype.val = some s ↔
        Leading.Admissible u ∧ (prior = none ∨ prior = some s)) := by
  obtain ⟨tree,pass,ready⟩ := reader eq ok h parseBudget
  exact ⟨tree,pass,ready,unchanged eq ok seen ready displayBudget⟩

abbrev spelling (s flags : JSString) :=
  input ([47] ++ UTF16.stringToCodePoints s ++ [47] ++ UTF16.stringToCodePoints flags)

/-- Link the generated literal and exact recovered UTF-16 arguments to
the actual tree chosen by the pattern reader, with any valid BMP flags. -/
theorem literalDisplay (eq : s.val = xs ++ [92,u]) (ok : Ordinary xs) (seen : Visible xs) (h : Flags flags)
    (legal : Leading.Admissible u) (readBudget displayBudget : Nat) :
    ∃ d : Parse {} .RegularExpressionLiteral [] (spelling s flags),
      isValidRegularExpressionLiteral true (root d) ∧
      (root d).regExpLiteral = some (s,flags) ∧
      ∃ tree, (totalParsePattern true s flags readBudget).val = some tree ∧
        Ready (bmp s flags tree) ∧
        (display (bmp s flags tree) displayBudget none).map Subtype.val = some s := by
  obtain ⟨tree,pass,ready,choice⟩ := selected eq ok seen h readBudget displayBudget
  have cert := (permitted (slots := bmp s flags tree) eq ok seen).mpr ⟨ready,legal⟩
  obtain ⟨d,good,args,_⟩ := displayed_literal cert
  exact ⟨d,good,args,tree,pass,ready,(choice none).mpr ⟨legal,.inl rfl⟩⟩

def source (u : Unit16) : JSString := ⟨[97,92,u],show 3 < 2^53 by decide⟩

theorem trailingEscapeBMP (u : Unit16) (legal : Leading.Admissible u) (readBudget displayBudget : Nat) :
    ∃ d : Parse {} .RegularExpressionLiteral [] (spelling (source u) JSString.empty),
      isValidRegularExpressionLiteral true (root d) ∧
      (root d).regExpLiteral = some (source u,JSString.empty) ∧
      ∃ tree, (totalParsePattern true (source u) JSString.empty readBudget).val = some tree ∧
        Ready (bmp (source u) JSString.empty tree) ∧
        (display (bmp (source u) JSString.empty tree) displayBudget none).map Subtype.val = some (source u) := by
  refine literalDisplay (xs := [97]) (u := u) rfl ?_ ?_ ⟨rfl,rfl,rfl⟩ legal readBudget displayBudget
  · intro p mem;cases List.mem_singleton.mp mem;unfold Plain;decide
  · intro x mem;cases List.mem_singleton.mp mem;decide

end Ecma262.RegExp.Reader.Trailing
