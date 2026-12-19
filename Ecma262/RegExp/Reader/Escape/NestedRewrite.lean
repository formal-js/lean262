module

public import Ecma262.RegExp.Reader.Escape.NestedRewriteCompile

@[expose] public section

namespace Ecma262.RegExp.Reader.NestedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {slots : Slots} {source flags out : JSString} {tree : Node} {annex : Bool}

def spellingFor (s : JSString) (fits : (s.val.flatMap emit).length < 2^53) : JSString :=
  if s.val = [] then emptyGroup else escaped s fits

theorem ready (uni : Unicode slots.flags) (valid : validFlags slots.flags = true)
    (parsed : Escape.parses slots slots.source slots.pattern) (safe : Direct slots.source) :
    Ready slots := by
  have domain := congrArg Option.isSome (Executable.compiled_eq slots)
  rw [Option.isSome_map,Compiles.compiled uni safe parsed] at domain
  exact UnicodeDisplay.initialized valid parsed (Option.isSome_iff_exists.mp domain.symm)

/-- Full result equality on the executable matchers. The source text of
the second slots record is the displayed spelling. Invalid starting
positions, mismatches and captures are all observable here. -/
theorem run_equivalent (cert : EscapePattern slots out) :
    ∃ t, Escape.parses slots out t ∧ captureNames slots.pattern = captureNames t ∧
      ∀ s i, (Executable.run slots s i).map Subtype.val =
        (Executable.run {slots with source := out, pattern := t} s i).map Subtype.val := by
  obtain ⟨_,_,_,t,parsed,names,same⟩ := displayed_literal cert
  refine ⟨t,(literal_compatibility cert.1).mp parsed,names.symm,?_⟩
  intro s i
  rw [Executable.run_eq,Executable.run_eq,same]

/-- Both the empty spelling and nonempty nested patterns. The conclusion
fixes this reader's choice and its subsequent reuse. The separate
EscapePattern proof gives the normative literal and matcher conditions. -/
theorem complete (uni : Unicode slots.flags) (valid : validFlags slots.flags = true)
    (parsed : Escape.parses slots slots.source slots.pattern) (safe : Direct slots.source)
    (fits : (slots.source.val.flatMap emit).length < 2^53) (budget next : Nat) :
    let out := spellingFor slots.source fits
    EscapePattern slots out ∧
      (display slots budget).map Subtype.val = some out ∧
      (display slots next (some out)).map Subtype.val = some out := by
  have ok := ready uni valid parsed safe
  dsimp only [spellingFor]
  split
  · rename_i e
    have eq : slots.source = JSString.empty := Subtype.ext e
    have can := canDisplay_empty ok eq
    have denied : ¬Escape.literal slots.source slots.flags := by
      intro h
      have impossible := UnicodeDisplay.necessary h
      rw [eq] at impossible;contradiction
    have order : candidates slots.source none = slots.source :: emptyGroup :: [] := by rw [eq];rfl
    have chosen := display_iff.mpr (.inl (displayOrCompact_of_display
      (pick_second ok order denied can budget)))
    exact ⟨can.sound ok,chosen,display_reuse chosen⟩
  · rename_i ne
    have chosen := selected uni ok safe ne fits budget
    exact ⟨(candidate uni valid parsed safe ne fits).sound ok,chosen,display_reuse chosen⟩

theorem total {readBudget : Nat} (uni : Unicode flags) (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags readBudget).val = some tree)
    (safe : Direct source) (fits : (source.val.flatMap emit).length < 2^53)
    (budget next : Nat) :
    let slots : Slots := ⟨source,flags,tree,annex⟩
    let out := spellingFor source fits
    (Executable.compiled slots).isSome = true ∧
      EscapePattern slots out ∧
      (display slots budget).map Subtype.val = some out ∧
      (display slots next (some out)).map Subtype.val = some out ∧
      ∃ t, Escape.parses slots out t ∧ captureNames slots.pattern = captureNames t ∧
        ∀ s i, (Executable.run slots s i).map Subtype.val =
          (Executable.run {slots with source := out, pattern := t} s i).map Subtype.val := by
  have parsed := UnicodeDisplay.read found
  obtain ⟨cert,fresh,reused⟩ := complete uni valid parsed safe fits budget next
  exact ⟨Compiles.compiled uni safe parsed,cert,fresh,reused,run_equivalent cert⟩

end Ecma262.RegExp.Reader.NestedRewrite
