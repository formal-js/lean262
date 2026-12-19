module

public import Ecma262.RegExp.Reader.Escape.LeadingPatterns

@[expose] public section

namespace Ecma262.RegExp.Reader.Leading
open Grammar PatternGrammar Respell
open Respell.AnnexMixed (Flags bmp)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {u : Unit16} {flags : JSString}

abbrev spelling (u : Unit16) (flags : JSString) :=
  input ([47] ++ UTF16.stringToCodePoints (source u) ++ [47] ++ UTF16.stringToCodePoints flags)

/-- Recover the exact UTF-16 constructor arguments and pass both literal
checks, including at isolated high and low surrogate code points. -/
theorem valid (h : Flags flags) (ok : Admissible u) :
    ∃ d : Parse {} .RegularExpressionLiteral [] (spelling u flags),
      isValidRegularExpressionLiteral true (root d) ∧
      (root d).regExpLiteral = some (source u,flags) := by
  obtain ⟨tree,ready⟩ := initialized u h
  have cert := (permitted (slots := bmp (source u) flags tree) rfl).mpr ⟨ready,ok⟩
  obtain ⟨d,pass,eq,_⟩ := displayed_literal cert
  exact ⟨d,pass,eq⟩

/-- Audit any successful initialization. The ordered grammar was used
to prove existence. The converse covers every successful parse tree,
without assuming a particular derivation chosen by a chart search. -/
theorem allParses {tree : Node} (h : Flags flags)
    (parsed : Escape.parses (bmp (source u) flags tree) (source u) tree) :
    Ready (bmp (source u) flags tree) := by
  have pass := parsed
  change success true (text (source u) (hasEitherUnicodeFlag (modeOf flags)))
    (flags.val.contains 117) (flags.val.contains 118) tree at pass
  rw [h.mode,h.noU,h.noV] at pass
  obtain ⟨s,meaning,good⟩ := Inverse.successGood (p := UTF16.single u) u.isLt pass
  refine ⟨h.valid,parsed,?_,[],meaning.names⟩
  let slots := bmp (source u) flags tree
  change ∃ fn, compile tree true slots.record = some fn
  have mode : modeOf slots.flags = .bmp := h.mode
  generalize slots.record = recd
  generalize modeOf slots.flags = m at mode recd
  subst m
  exact good.pattern meaning recd

theorem reader (u : Unit16) (h : Flags flags) (budget : Nat) :
    ∃ tree, (totalParsePattern true (source u) flags budget).val = some tree ∧
      Ready (bmp (source u) flags tree) := by
  match totalParsePattern true (source u) flags budget with
  | ⟨none,no⟩ =>
    obtain ⟨tree,ready⟩ := initialized u h
    exact (no ⟨tree,ready.parsed⟩).elim
  | ⟨some tree,parsed⟩ => exact ⟨tree,rfl,allParses h parsed⟩

/-- The actual parser and display policy use independent budgets. Even
for a fresh heap the literal spelling is a policy choice under
EscapeRegExpPattern, not a uniqueness requirement on implementations. -/
theorem selected (u : Unit16) (h : Flags flags) (parseBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern true (source u) flags parseBudget).val = some tree ∧
      Ready (bmp (source u) flags tree) ∧
      ∀ prior, ((display (bmp (source u) flags tree) displayBudget prior).map Subtype.val =
        some (source u) ↔ Admissible u ∧ (prior = none ∨ prior = some (source u))) := by
  obtain ⟨tree,eq,ready⟩ := reader u h parseBudget
  refine ⟨tree,eq,ready,fun prior => ?_⟩
  exact (unchanged (slots := bmp (source u) flags tree) (u := u) rfl displayBudget prior).trans
    (and_iff_right ready)

/-- The no-flags literal case. This includes all eleven punctuation
characters sometimes set aside in tests, and every lone surrogate. -/
theorem leadingEscapeBMP (u : Unit16) (ok : Admissible u) (readBudget displayBudget : Nat) :
    ∃ d : Parse {} .RegularExpressionLiteral [] (spelling u JSString.empty),
      isValidRegularExpressionLiteral true (root d) ∧
      (root d).regExpLiteral = some (source u,JSString.empty) ∧
      ∃ tree, (totalParsePattern true (source u) JSString.empty readBudget).val = some tree ∧
        Ready (bmp (source u) JSString.empty tree) ∧
        (display (bmp (source u) JSString.empty tree) displayBudget none).map Subtype.val =
          some (source u) := by
  have h : Flags JSString.empty := ⟨rfl,rfl,rfl⟩
  obtain ⟨d,good,args⟩ := valid h ok
  obtain ⟨tree,parsed,ready,choice⟩ := selected u h readBudget displayBudget
  exact ⟨d,good,args,tree,parsed,ready,(choice none).mpr ⟨ok,.inl rfl⟩⟩

end Ecma262.RegExp.Reader.Leading
