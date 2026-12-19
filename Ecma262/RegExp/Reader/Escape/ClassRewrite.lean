module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteParser

@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeRewrite.Tail UnicodeDisplay UTF16 EscapedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {xs ys : Source} {slots : Slots} {s : JSString}

theorem Moves.visible_output (plan : Moves .outside (input xs) (input ys) .outside)
    (ne : xs ≠ []) (closed : Closed ys) : visible ys = true := by
  have non := plan.nonempty (by rw [Inverse.pts_input];exact ne)
  rw [Inverse.pts_input] at non
  apply (body_iff closed non).mpr
  have ok := plan.valid
  rw [AnnexAudit.Priority.spelled] at ok
  exact ok



/-- A second-candidate derivation using the actual proposal, parse,
early-error and compilation relations. First-candidate success is not
required, nor is prior knowledge of a compiled matcher. -/
theorem candidate (uni : Unicode slots.flags) (valid : validFlags slots.flags = true)
    (parsed : Escape.parses slots slots.source slots.pattern)
    (ne : slots.source.val ≠ [])
    (fits : (propose false slots.source.val).length < 2^53) :
    CanDisplay slots (proposed slots.source fits) := by
  let k := context slots.annexB slots.flags
  have yes : accepted k.annex k.unicode k.sets true (stringToCodePoints slots.source)
      slots.pattern := (accepted_iff uni parsed _ _).mp parsed
  obtain ⟨dest,t,plan,accept,edit⟩ := reparse (k := k) rfl yes
  have printed := plan.printed fits
  have closed : Closed dest := by
    obtain ⟨_,d,_⟩ := accept
    exact UnicodeDisplay.closed (c := cfgN k _) k.main d
  refine ⟨?_,t,(accepted_iff uni parsed _ _).mpr (printed.symm ▸ accept),
    edit.aligned (Domain.present uni parsed)⟩
  apply (UnicodeDisplay.literal_iff _ valid).mpr
  · rw [printed]
    exact plan.visible_output (nonempty ne true) closed
  · rw [printed];exact closed

theorem selected (uni : Unicode slots.flags) (ok : Ready slots)
    (ne : slots.source.val ≠ [])
    (fits : (propose false slots.source.val).length < 2^53) (budget : Nat) :
    (display slots budget).map Subtype.val = some (proposed slots.source fits) := by
  by_cases lex : visible (stringToCodePoints slots.source) = true
  · have closed := UnicodeDisplay.main_closed (UnicodeDisplay.main_of_unicode uni) ok.parsed
    have unchanged : proposed slots.source fits = slots.source :=
      Subtype.ext (Tail.suffix ((body_iff closed (nonempty ne true)).mp lex))
    rw [unchanged]
    exact (UnicodeDisplay.unchanged (UnicodeDisplay.main_of_unicode uni) ok budget none).mpr ⟨lex,.inl rfl⟩
  have no : ¬ Escape.literal slots.source slots.flags := fun h => lex (UnicodeDisplay.necessary h)
  have order : ∃ rest, candidates slots.source none = slots.source :: proposed slots.source fits :: rest := by
    have non : slots.source.val.isEmpty = false := by simp [ne]
    rw [candidates,pointwise,non]
    simp only [Bool.false_eq_true,↓reduceIte,List.filterMap_cons]
    rw [fromUnits,dite_eq_left fits]
    exact ⟨_,rfl⟩
  obtain ⟨_,position⟩ := order
  have pass := candidate uni ok.flags ok.parsed ne fits
  exact display_iff.mpr (.inl (displayOrCompact_of_display (pick_second ok position no pass budget)))

theorem complete (uni : Unicode slots.flags) (ok : Ready slots)
    (fits : (propose false slots.source.val).length < 2^53) (budget next : Nat) :
    let out := spellingFor slots.source fits
    EscapePattern slots out ∧
      (display slots budget).map Subtype.val = some out ∧
      (display slots next (some out)).map Subtype.val = some out := by
  dsimp only [spellingFor]
  split
  · rename_i empty
    have direct : NestedRewrite.Direct slots.source := by simp [NestedRewrite.Direct,empty]
    have size : (slots.source.val.flatMap emit).length < 2^53 := by rw [empty];decide
    simpa only [NestedRewrite.spellingFor,empty,↓reduceIte] using
      NestedRewrite.complete uni ok.flags ok.parsed direct size budget next
  · rename_i ne
    have chosen := selected uni ok ne fits budget
    exact ⟨(candidate uni ok.flags ok.parsed ne fits).sound ok,chosen,display_reuse chosen⟩


variable {source flags : JSString} {tree : Node} {annex : Bool}

/-- Every successfully parsed /u or /v pattern with valid flags has
this spelling whenever the proposed String fits. There are no grammar
side conditions, even for line terminators in class strings or ranges.
Other implementations may choose different equivalent spellings. -/
theorem all_display {readBudget : Nat} (u : Unicode flags) (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags readBudget).val = some tree)
    (fits : (propose false source.val).length < 2^53)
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
  have parsed := UnicodeDisplay.read found
  have ready := Leaf.initialized u valid parsed
  obtain ⟨cert,fresh,reused⟩ := complete u ready fits budget next
  exact ⟨Leaf.unicode_compiles u parsed,cert,fresh,reused,NestedRewrite.run_equivalent cert⟩

end Ecma262.RegExp.Reader.ClassRewrite
