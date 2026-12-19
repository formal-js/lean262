module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteBar

@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell Respell.Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {xs ys : Source} {source flags : JSString} {tree : Node} {annex : Bool} {slots : Slots}

/-- A top-level alternative made from literal PatternCharacters, dots
and start/end assertions, with at least one slash or line terminator.
The remaining disjunction must not itself contain any of these five
code points. There is no syntactic or capture restriction on it. -/
structure Fragment (s : JSString) (xs ys : Source) : Prop where
  split : UTF16.stringToCodePoints s = xs ++ 124 :: ys
  first : Flat xs
  affected : ¬ Clear xs
  rest : Clear ys

theorem Fragment.fork (h : Fragment slots.source xs ys)
    (uni : Unicode slots.flags) (parsed : Escape.parses slots slots.source slots.pattern) :
    Fork slots.pattern xs ys := by
  obtain ⟨_,d,_,eq,_⟩ := (accepted_iff uni parsed _ _).mp parsed
  rw [← eq]
  exact Bar.fork (by simp [config]) d h.first (by rw [h.split])

/-- This branch theorem covers all admitted derivations, regardless
of how the chart selected the node or whether there are alternatives. -/
theorem selected (h : Fragment slots.source xs ys) (uni : Unicode slots.flags)
    (ok : Ready slots) (size : (slots.source.val.flatMap emit).length < 2^53) (budget : Nat) :
    (display slots budget).map Subtype.val = some (escaped slots.source size) :=
  picked uni ok (Domain.present uni ok.parsed) (h.fork uni ok.parsed)
    h.first h.affected h.rest size budget

theorem certified (h : Fragment slots.source xs ys) (uni : Unicode slots.flags)
    (ok : Ready slots) (size : (slots.source.val.flatMap emit).length < 2^53) :
    EscapePattern slots (escaped slots.source size) :=
  (transfer uni ok (Domain.present uni ok.parsed) (h.fork uni ok.parsed)
    h.first h.rest size).2.sound ok

/-- No assumption of compiler totality or shape completeness. Existence
of a result in the original escape relation is sufficient. -/
theorem complete (h : Fragment slots.source xs ys) (uni : Unicode slots.flags)
    (size : (slots.source.val.flatMap emit).length < 2^53) (budget : Nat) :
    (display slots budget).map Subtype.val = some (escaped slots.source size) ↔
      ∃ out, EscapePattern slots out := by
  constructor
  · intro success
    obtain ⟨answer,_⟩ := Option.map_eq_some_iff.mp success
    exact ⟨answer.val,answer.property⟩
  · rintro ⟨_,ok⟩
    exact selected h uni (Ready.necessary ok) size budget

/-- Connect actual parser and compiler results to the fresh selection
and to a replay with independently chosen chart budgets. -/
theorem reader {readBudget : Nat} (h : Fragment source xs ys) (uni : Unicode flags)
    (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags readBudget).val = some tree)
    (size : (source.val.flatMap emit).length < 2^53) (budget next : Nat) :
    let s : Slots := ⟨source,flags,tree,annex⟩
    let out := escaped source size
    (Executable.compiled s).isSome = true ↔
      (display s budget).map Subtype.val = some out ∧
      (display s next (some out)).map Subtype.val = some out := by
  let s : Slots := ⟨source,flags,tree,annex⟩
  have domain := congrArg Option.isSome (Executable.compiled_eq s)
  rw [Option.isSome_map] at domain
  constructor
  · intro compiled
    have ok := UnicodeDisplay.initialized valid (UnicodeDisplay.read found)
      (Option.isSome_iff_exists.mp (domain.symm.trans compiled))
    have result := selected h uni ok size budget
    exact ⟨result,display_reuse result⟩
  · rintro ⟨result,_⟩
    obtain ⟨_,cert⟩ := (complete h uni size budget).mp result
    exact domain.trans (Option.isSome_iff_exists.mpr (Ready.necessary cert).compiled)

/-- Both grammars, exact UTF-16 recovery and all inputs and match
positions. The capture-name list includes each capture's own index. -/
theorem semantic (h : Fragment slots.source xs ys) (uni : Unicode slots.flags)
    (ok : Ready slots) (size : (slots.source.val.flatMap emit).length < 2^53) :
    let out := escaped slots.source size
    ∃ d : Parse {} .RegularExpressionLiteral [] (input ([47] ++
        UTF16.stringToCodePoints out ++ [47] ++ UTF16.stringToCodePoints slots.flags)),
      isValidRegularExpressionLiteral slots.annexB (root d) ∧
      (root d).regExpLiteral = some (out,slots.flags) ∧
      ∃ tree, literalPattern slots.annexB (UTF16.stringToCodePoints out)
        (UTF16.stringToCodePoints slots.flags) (some tree) ∧
        captureNames tree = captureNames slots.pattern ∧
        ∀ s i, matchAt slots s i = matchAt {slots with source := out,pattern := tree} s i :=
  displayed_literal (certified h uni ok size)

end Ecma262.RegExp.Reader.UnicodeRewrite
