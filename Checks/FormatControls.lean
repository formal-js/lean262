import Ecma262.Grammar.FormatControls

namespace Checks.FormatControls
open Ecma262 Ecma262.Grammar Ecma262.Grammar.FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem table_sizes : points.length = 170 ∧ points.Nodup ∧
    whitePoints.length = 21 ∧ whitePoints.Nodup := by decide +kernel

theorem directions (c : Config) : Admitted c 0x200E ∧ Admitted c 0x200F ∧ Admitted c 0x2069 :=
  ⟨(unicode_format_controls c 0x200E rfl).1,(unicode_format_controls c 0x200F rfl).1,
   (unicode_format_controls c 0x2069 rfl).1⟩

theorem non_bmp (c : Config) :
    (units 0xE007F).val = [0xDB40,0xDC7F] ∧
    ∃ d : Parse c .RegularExpressionLiteral [] (input [47,0xE007F,47,117]),
      RegExp.literalText (root d) = some ([0xE007F],[117]) ∧
      RegExp.isValidRegularExpressionLiteral c.annexB (root d) :=
  ⟨rfl,(unicode_format_controls c 0xE007F rfl).1.pattern⟩

theorem joiners (c : Config) (p : CodePoint) (join : p = 0x200C ∨ p = 0x200D) :
    (∃ d : Parse c .IdentifierName [] (input [97,p]), identifierCodePoints (root d) = some [97,p]) ∧
      ¬lexical c .IdentifierStartChar [p] [] ∧ RegExp.literalFlagsValid [117,p] = false := by
  have cf : IsFormat p := by rcases join with rfl|rfl <;> rfl
  exact ⟨(joined_iff c cf).mpr (by rcases join with rfl|rfl <;> decide),
    (identifier_grammar cf c [] []).1,(unicode_format_controls c p cf).1.flags (by simp)⟩

theorem no_break_distinction : White 0xFEFF ∧ White 0x00A0 ∧ White 0x202F ∧
    ¬White 0x200B ∧ ¬White 0x0085 ∧ ¬White 0x2028 ∧ ¬White 0x2029 := by
  simp only [white_iff]
  decide

theorem mixed_separators (c : Config) (pending : Source) :
    containsLT (pending ++ [9,0xFEFF,0x2007,0x3000]) = containsLT pending ∧
    ∀ r t, Scan c false pending (List.replicate 4 (r,t)) [9,0xFEFF,0x2007,0x3000] [] := by
  have h : ∀ p ∈ ([9,0xFEFF,0x2007,0x3000] : Source), White p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro p (rfl|rfl|rfl|rfl) <;> rw [white_iff] <;> decide
  exact scan_between (c := c) (pending := pending) h .endOfInput

private def trailingOption (d : Derivation c r env [.call n args] ts rest) (a : Atom) :
    Derivation c r env [.call n args,.opt a] ts rest := by
  cases d with
  | call member params sub constraint next =>
    cases next
    exact .call member params sub constraint (.skip .done)

/-- Under Annex B a leading BOM can be consumed as part of the
longer HTML closing comment. The whole match is still trivia. -/
theorem annex_close (p : CodePoint) (w : White p) :
    Longest {annexB := true} .initial [p,45,45,62] [p,45,45,62] [] ∧
    trivia {annexB := true} [p,45,45,62] [] := by
  let c : Config := {annexB := true}
  have candidate : lexical c Goal.initial.nt [p,45,45,62] [] := by
    obtain ⟨d⟩ := (white_lexical c p [45,45,62] [45,45,62]).mpr ⟨w,rfl⟩
    refine ⟨Derivation.call (part := input [p,45,45,62]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      (by simp) ?_ rfl .done⟩
    refine Derivation.call (part := input [p,45,45,62]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.take ?_) rfl .done
    exact Derivation.call (part := input [p]) (ts := input [45,45,62]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (trailingOption d _)
      rfl (.skip (.chars (ps := [45,45,62]) (ts := []) rfl (.skip .done)))
  have noNumber : ¬lexical c .NumericLiteral [p,45,45,62] [] :=
    fun lex => white_excluded (chunk := [p,45,45,62]) (rest := []) w
      (.inr (.inr (.inl rfl))) lex (by simp)
  exact ⟨⟨rfl,by simp,candidate,fun _ _ => Nat.zero_le _,fun h => False.elim (noNumber h)⟩,
    white_trivia (g := .initial) w candidate⟩

theorem leading_bom :
    ¬Longest {annexB := true} .initial [0xFEFF,45,45,62] [0xFEFF] [45,45,62] ∧
    Longest {annexB := true,moduleGoal := true} .initial [0xFEFF,45,45,62] [0xFEFF] [45,45,62] := by
  have w : White 0xFEFF := (format_white (p := 0xFEFF) rfl).mpr rfl
  exact ⟨fun h => by have := (h.unique (annex_close _ w).1).1; contradiction,
    white_longest _ _ w _ (fun _ => rfl)⟩

end Checks.FormatControls
