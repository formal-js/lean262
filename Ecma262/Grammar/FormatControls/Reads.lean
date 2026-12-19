module

public import Ecma262.Grammar.Lexing

@[expose] public section

namespace Ecma262.Grammar.FormatControls

variable {c : Config} {n : NT}

/-- One complete lexical nonterminal, retaining any enclosing parameter
assignment and unconsumed suffix, including in the middle of a token. -/
abbrev Reads (c : Config) (n : NT) (ps : Source) :=
  ∀ {env body rest finish}, Derivation c (productions c) env body rest finish →
    Derivation c (productions c) env (.call n [] :: body) (input ps ++ rest) finish

theorem readsLexical {ps : Source} (read : Reads c n ps) (tail : Source) :
    lexical c n (ps ++ tail) tail := by
  unfold lexical
  rw [show input (ps ++ tail) = input ps ++ input tail from List.map_append]
  exact ⟨read .done⟩

end Ecma262.Grammar.FormatControls
