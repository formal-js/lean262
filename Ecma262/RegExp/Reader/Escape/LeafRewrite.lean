module

public import Ecma262.RegExp.Reader.Escape.LeafCompile

@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite EscapedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {source flags : JSString} {tree : Node} {annex : Bool}

/-- All successful Unicode-mode or Unicode-sets-mode patterns without
bracketed character classes or property escapes. In particular the input
may contain arbitrary escapes, numeric and named backreferences, local
modifiers, captures, lookarounds, repetitions and disjunctions. Both
compilation and display succeed. The size check is on the exact UTF-16
proposal. No matcher or compilation premise is needed. -/
theorem total {readBudget : Nat} (u : Unicode flags) (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags readBudget).val = some tree)
    (syntaxOK : intrinsic tree = true) (fits : (propose false source.val).length < 2^53)
    (budget next : Nat) :
    let slots : Slots := ⟨source,flags,tree,annex⟩
    let out := spellingFor source fits
    (Executable.compiled slots).isSome = true ∧
      EscapePattern slots out ∧
      (display slots budget).map Subtype.val = some out ∧
      (display slots next (some out)).map Subtype.val = some out ∧
      ∃ t, Escape.parses slots out t ∧ captureNames tree = captureNames t ∧
        ∀ s i, (Executable.run slots s i).map Subtype.val =
          (Executable.run {slots with source := out, pattern := t} s i).map Subtype.val := by
  have ok := compiled u (UnicodeDisplay.read found) syntaxOK
  exact ⟨ok,(EscapedRewrite.reader u valid found (clean syntaxOK) fits budget next).mp ok⟩

end Ecma262.RegExp.Reader.Leaf
