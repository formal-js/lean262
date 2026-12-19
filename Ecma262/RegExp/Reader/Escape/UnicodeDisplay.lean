module

public import Ecma262.RegExp.Reader.Escape.UnicodeDisplayCaptures
public import Ecma262.RegExp.Reader.Escape.UnicodeDisplayUnits

@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeDisplay
open Grammar Respell
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {slots : Slots} {source flags : JSString} {tree : Node} {annex : Bool}

/-- The reader attempts a literal with the original body first. This is
a policy of this implementation. EscapeRegExpPattern itself permits
other equivalent spellings with a consistent choice for the same pair. -/
theorem choice (slots : Slots) (budget : Nat) (prior : Option JSString) :
    (display slots budget prior).map Subtype.val = some slots.source ↔
    EscapePattern slots slots.source ∧ (prior = none ∨ prior = some slots.source) := by
  constructor
  · intro found
    constructor
    · cases h : display slots budget prior with
      | none => rw [h] at found; contradiction
      | some proof =>
        rw [h] at found
        rw [← Option.some.inj found]
        exact proof.property
    · cases prior with
      | none => exact .inl rfl
      | some old => exact .inr (congrArg some (display_stable slots budget old found).symm)
  · rintro ⟨pass,cache⟩
    obtain ⟨ok,lexical⟩ := (input_iff _).mp pass
    have fresh := display_iff.mpr (.inl (displayOrCompact_of_display (Mixed.pick_first ok lexical budget)))
    rcases cache with rfl|rfl
    · exact fresh
    · exact display_reuse fresh

/-- Identity requires no comparison with a different parse tree. The
compiler domain test remains explicit, since initialization records a
successful parse before executing the partial compiler. -/
theorem permitted (valid : validFlags slots.flags = true)
    (parsed : Escape.parses slots slots.source slots.pattern) :
    EscapePattern slots slots.source ↔
      (Executable.compiled slots).isSome = true ∧ printableBody (UTF16.stringToCodePoints slots.source) = true := by
  rw [input_iff,← all_literal_iff valid]
  have e := congrArg Option.isSome (Executable.compiled_eq slots)
  rw [Option.isSome_map] at e
  rw [e,Option.isSome_iff_exists]
  exact ⟨fun ⟨ok,lex⟩ => ⟨ok.compiled,lex⟩,fun ⟨fn,lex⟩ => ⟨initialized valid parsed fn,lex⟩⟩

theorem main_permitted (main : Main slots) (valid : validFlags slots.flags = true)
    (parsed : Escape.parses slots slots.source slots.pattern) :
    EscapePattern slots slots.source ↔
      (Executable.compiled slots).isSome = true ∧ visible (UTF16.stringToCodePoints slots.source) = true := by
  rw [permitted valid parsed,← all_literal_iff valid,literal_iff (main_closed main parsed) valid]

/-- All admitted patterns of the main grammar with a compiled matcher.
In particular there is no restriction on nested /v sets, group names,
backreferences, lookaround, repetitions or the number of alternatives. -/
theorem unchanged (main : Main slots) (ok : Ready slots) (budget : Nat) (prior : Option JSString) :
    (display slots budget prior).map Subtype.val = some slots.source ↔
      visible (UTF16.stringToCodePoints slots.source) = true ∧
      (prior = none ∨ prior = some slots.source) := by
  have yes := congrArg Option.isSome (Executable.compiled_eq slots)
  rw [Option.isSome_map,Option.isSome_iff_exists.mpr ok.compiled] at yes
  rw [choice,main_permitted main ok.flags ok.parsed,yes,eq_self,true_and]

theorem read {readBudget : Nat}
    (found : (totalParsePattern annex source flags readBudget).val = some tree) :
    Escape.parses ⟨source,flags,tree,annex⟩ source tree := by
  have ok := (totalParsePattern annex source flags readBudget).property
  rw [found] at ok
  exact ok

/-- Exact identity criterion from the actual total parser and the
executable compiler, independent of both optimization budgets. -/
theorem reader {readBudget : Nat} (valid : validFlags flags = true)
    (unicode : (flags.val.contains 117 || flags.val.contains 118) = true)
    (found : (totalParsePattern annex source flags readBudget).val = some tree)
    (budget : Nat) (prior : Option JSString) :
    (display ⟨source,flags,tree,annex⟩ budget prior).map Subtype.val = some source ↔
      (Executable.compiled ⟨source,flags,tree,annex⟩).isSome = true ∧
      visible (UTF16.stringToCodePoints source) = true ∧ (prior = none ∨ prior = some source) := by
  exact (choice _ budget prior).trans ((and_congr_left' (main_permitted
    (main_of_unicode unicode) valid (read found))).trans and_assoc)

theorem delimiter_free {readBudget : Nat} (valid : validFlags flags = true)
    (unicode : (flags.val.contains 117 || flags.val.contains 118) = true)
    (found : (totalParsePattern annex source flags readBudget).val = some tree)
    (compiled : (Executable.compiled ⟨source,flags,tree,annex⟩).isSome = true)
    (ne : UTF16.stringToCodePoints source ≠ [])
    (safe : ∀ p ∈ UTF16.stringToCodePoints source, p.val ∉ [47,10,13,8232,8233])
    (budget : Nat) :
    (display ⟨source,flags,tree,annex⟩ budget).map Subtype.val = some source :=
  (reader valid unicode found budget none).mpr ⟨compiled,no_delimiters ne safe,.inl rfl⟩

/-- Independently of the compiler's domain, on this language the
unchanged spelling passes the literal's own early errors. It reproduces
the very same Pattern tree, exact UTF-16 units and exact flags. -/
theorem reparses (main : Main slots) (valid : validFlags slots.flags = true)
    (parsed : Escape.parses slots slots.source slots.pattern)
    (spelling : visible (UTF16.stringToCodePoints slots.source)) :
    ∃ d : Parse {} .RegularExpressionLiteral []
      (input ([47] ++ UTF16.stringToCodePoints slots.source ++ [47] ++ UTF16.stringToCodePoints slots.flags)),
      isValidRegularExpressionLiteral slots.annexB (root d) ∧
      (root d).regExpLiteral = some (slots.source,slots.flags) ∧
      literalPattern slots.annexB (UTF16.stringToCodePoints slots.source)
        (UTF16.stringToCodePoints slots.flags) (some slots.pattern) := by
  obtain ⟨d,b,f⟩ := (literal_iff (main_closed main parsed) valid).mpr spelling
  have txt : literalText (root d) =
      some (UTF16.stringToCodePoints slots.source,UTF16.stringToCodePoints slots.flags) := by
    obtain ⟨⟨x,y⟩,eq,ex⟩ := Option.map_eq_some_iff.mp b
    rw [flagText,eq] at f
    exact eq.trans (congrArg some (Prod.ext ex (Option.some.inj f)))
  have accepted := (literal_compatibility valid).mpr parsed
  refine ⟨d,⟨_,_,txt,(flag_compatibility valid).1,slots.pattern,accepted⟩,?_,accepted⟩
  simp only [Node.regExpLiteral,txt,roundtrip,fromUnits,
    dite_eq_left slots.source.property,dite_eq_left slots.flags.property,pure,bind,Option.bind]

/-- Completeness relative to the specified output relation, without
a separate compiler premise. If an equivalent spelling exists at all,
the reader returns the original one on this entire input language. -/
theorem complete (main : Main slots)
    (spelling : visible (UTF16.stringToCodePoints slots.source)) (budget : Nat) :
    (display slots budget).map Subtype.val = some slots.source ↔
      ∃ out, EscapePattern slots out := by
  constructor
  · exact fun shown => ⟨slots.source,((choice _ _ _).mp shown).1⟩
  · rintro ⟨out,valid⟩
    exact (unchanged main (Ready.necessary valid) budget none).mpr ⟨spelling,.inl rfl⟩

/-- A visible accepted pattern that is left without a display can
only have failed compilation. Conversely that failure rules out
every spelling in the current relation, including a rewritten one. -/
theorem failure (main : Main slots) (valid : validFlags slots.flags = true)
    (parsed : Escape.parses slots slots.source slots.pattern)
    (spelling : visible (UTF16.stringToCodePoints slots.source)) (budget : Nat) :
    display slots budget = none ↔ (Executable.compiled slots).isSome = false := by
  have pos := (main_permitted main valid parsed).trans
    (and_iff_left spelling)
  constructor
  · intro missing
    apply Bool.eq_false_iff.mpr
    intro yes
    have found := (choice _ budget none).mpr ⟨pos.mpr yes,.inl rfl⟩
    rw [missing] at found
    contradiction
  · intro no
    cases e : display slots budget with
    | none => rfl
    | some answer =>
      have yes := pos.mp ((choice _ budget none).mp
        ((complete main spelling budget).mpr ⟨_,answer.property⟩)).1
      rw [no] at yes
      contradiction

end Ecma262.RegExp.Reader.UnicodeDisplay
