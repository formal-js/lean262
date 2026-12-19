module

public import Ecma262.Runtime.StrictMode.Traversal

@[expose] public section

namespace Ecma262.Runtime
open Grammar SourceCode

/-- Evidence used inside a syntax tree. The entry determines the grammar
configuration and initial strictness. The grammar goal and its arguments
belong to the actual parse. In particular a dynamic constructor performs
three independent parses, none of which must parse as a whole Script. -/
structure CheckedTree (entry : Entry) (f : Features) (src : Source) (n : Node) : Prop where
  syntaxTree : ∃ goal args, ASI.RefinedText (entry.config f) goal args src n
  checks : checkTreeMode {entry.config f with strict := entry.origin.initial n} f n false = .ok ()

variable {entry : Entry} {f : Features} {src : Source} {n : Node}

theorem CheckedTree.complete (h : CheckedTree entry f src n) : fullyRefined n = true := by
  obtain ⟨_,_,parsed⟩ := h.syntaxTree
  exact parsed.complete

theorem CheckedTree.of_accepted (ok : Accepted entry f src n) : CheckedTree entry f src n :=
  ⟨⟨_,_,ok.parsed⟩,((AnnexC.sequence_ok _ _).mp ok.errors).1⟩

end Ecma262.Runtime
