module

public import Ecma262.RegExp.Reader.Escape.EscapedRewriteClassClean

@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeRewrite.Tail UnicodeDisplay UTF16
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {slots : Slots} {source flags : JSString} {tree : Node} {annex : Bool}

/-- The spelling chosen by this reader. EscapeRegExpPattern itself
allows other consistent spellings with equivalent behavior. -/
def spellingFor (s : JSString) (fits : (propose false s.val).length < 2^53) : JSString :=
  if s.val = [] then emptyGroup else proposed s fits

theorem of_between (uni : Unicode slots.flags)
    (parsed : Escape.parses slots slots.source slots.pattern)
    (h : Between ((stringToCodePoints slots.source).map Fin.val)) :
    classesClean slots.pattern = true := by
  let k := context slots.annexB slots.flags
  exact Between.clean (k := k) ((accepted_iff uni parsed _ _).mp parsed) h

/-- Escape, capture and class syntax can occur at any nesting depth in
both Unicode modes. Neither early errors nor the source parser's recursive
production priorities are weakened when replaying an existing escape. -/
theorem complete (uni : Unicode slots.flags) (ok : Ready slots)
    (clean : classesClean slots.pattern = true)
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
    let k := context slots.annexB slots.flags
    have yes : accepted k.annex k.unicode k.sets true (stringToCodePoints slots.source)
        slots.pattern := (accepted_iff uni ok.parsed _ _).mp ok.parsed
    have safe := (class_criterion (k := k) yes).mpr clean
    have chosen := selected uni ok safe ne fits budget
    exact ⟨(candidate uni ok.flags ok.parsed safe ne fits).sound ok,chosen,display_reuse chosen⟩

/-- Relative completeness for the entire specified domain. This is an
equivalence with existence of any normative spelling in the model,
without a prior assumption that compilation succeeded. -/
theorem existence_iff (uni : Unicode slots.flags)
    (clean : classesClean slots.pattern = true)
    (fits : (propose false slots.source.val).length < 2^53) :
    (∃ out, EscapePattern slots out) ↔ EscapePattern slots (spellingFor slots.source fits) :=
  ⟨fun ⟨_,cert⟩ => (complete uni (Ready.necessary cert) clean fits 0 0).1, fun h => ⟨_,h⟩⟩

/-- Exact domain and algorithmic result from the actual reader. All
public match results, including captures, must agree at every input and
starting index. The proof does not infer compiler totality from parsing. -/
theorem reader {readBudget : Nat} (uni : Unicode flags) (valid : validFlags flags = true)
    (found : (totalParsePattern annex source flags readBudget).val = some tree)
    (clean : classesClean tree = true) (fits : (propose false source.val).length < 2^53)
    (budget next : Nat) :
    let slots : Slots := ⟨source,flags,tree,annex⟩
    let out := spellingFor source fits
    (Executable.compiled slots).isSome = true ↔
      EscapePattern slots out ∧
      (display slots budget).map Subtype.val = some out ∧
      (display slots next (some out)).map Subtype.val = some out ∧
      ∃ t, Escape.parses slots out t ∧ captureNames tree = captureNames t ∧
        ∀ s i, (Executable.run slots s i).map Subtype.val =
          (Executable.run {slots with source := out, pattern := t} s i).map Subtype.val := by
  let s : Slots := ⟨source,flags,tree,annex⟩
  have domain := congrArg Option.isSome (Executable.compiled_eq s)
  rw [Option.isSome_map] at domain
  constructor
  · intro compiled
    have ok := UnicodeDisplay.initialized valid (UnicodeDisplay.read found)
      (Option.isSome_iff_exists.mp (domain.symm.trans compiled))
    obtain ⟨cert,fresh,reused⟩ := complete uni ok clean fits budget next
    exact ⟨cert,fresh,reused,NestedRewrite.run_equivalent cert⟩
  · rintro ⟨cert,_⟩
    exact domain.trans (Option.isSome_iff_exists.mpr (Ready.necessary cert).compiled)

end Ecma262.RegExp.Reader.EscapedRewrite
