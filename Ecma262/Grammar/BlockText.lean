module

public import Ecma262.Grammar.BlockText.Structure
public import Ecma262.Grammar.BlockText.Contexts
public import Ecma262.Grammar.SourceCode

@[expose] public section

namespace Ecma262.Grammar.BlockText
open ASI SourceCode

/-- The right operand of a concatenation may contain arbitrarily many
statements and arbitrarily deeply nested blocks. -/
theorem Balanced.append {xs ys : Source} (a : Balanced xs) (b : Balanced ys) :
    Balanced (xs ++ ys) := by
  induction b with
  | nil => simpa using a
  | semi _ ih => rw [← List.append_assoc]; exact .semi ih
  | block _ body ih _ => rw [← List.append_assoc]; exact .block ih body

theorem syntaxTree (entry : Entry) (c : Config) {src : Source} (h : Balanced src) :
    ∃ d : Parse c entry.goal [] (input src), fullyRefined (root d) = true := by
  cases entry with
  | script | eval => exact (h.lists c).script.parse
  | module => exact (h.lists c).module.parse

/-- The entire source is retained, without any virtual punctuation,
discarded trivia, or trailing unconsumed code points. -/
theorem parsed_span (entry : Entry) (c : Config) {src : Source} (h : Balanced src) :
    ∃ tree, RefinedText c entry.goal [] src tree ∧ tree.span = input src := by
  have syn : LexicalAudit.syntactic entry.goal := by cases entry <;> rfl
  have out : exteriorNT entry.goal := by cases entry <;> rfl
  obtain ⟨gs,lex⟩ := lexed c syn out (before := []) (by simp [Clean])
    (entry.goal == .Script || entry.goal == .Module) h.marks (fun _ => h.initial)
  obtain ⟨d,ready⟩ := syntaxTree entry c h
  have steps := copied c entry.goal [] src (roles .other d)
    (by simpa [input] using roles_count d .other)
  exact ⟨_,.parsed lex d steps ⟨.unchanged,ready⟩,restored_root d steps .unchanged⟩

/-- Constructive existence for the script, module and eval entry points,
including the enabled Annex B alternatives and the caller's strictness. -/
theorem parsed (entry : Entry) (features : Features) {src : Source} (h : Balanced src) :
    ∃ tree, RefinedText (entry.config features) entry.goal [] src tree := by
  obtain ⟨tree,parse,_⟩ := parsed_span entry (entry.config features) h
  exact ⟨tree,parse⟩

end Ecma262.Grammar.BlockText
