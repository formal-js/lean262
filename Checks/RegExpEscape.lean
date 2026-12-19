import Ecma262.RegExp.Escape

namespace Checks.RegExpEscape
open Ecma262 Ecma262.Grammar Ecma262.RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem encoded_nonempty (p : CodePoint) : encodeForRegExpEscape p ≠ [] := by
  unfold encodeForRegExpEscape
  split
  · exact List.cons_ne_nil _ _
  split
  · exact List.cons_ne_nil _ _
  split
  · split
    · exact List.cons_ne_nil _ _
    unfold UTF16.encode
    split <;> exact List.cons_ne_nil _ _
  unfold UTF16.encode
  split <;> exact List.cons_ne_nil _ _

def step (acc : Units) (p : CodePoint) : Units :=
  if acc.isEmpty && Escape.initialAlphaNumeric p then Escape.byteEscape p.val
  else acc ++ encodeForRegExpEscape p

theorem nonempty_accumulator (ps : List CodePoint) (acc : Units) (ne : acc ≠ []) :
    ps.foldl step acc = acc ++ ps.flatMap encodeForRegExpEscape := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,show step acc p = acc ++ encodeForRegExpEscape p by simp [step,ne]]
    rw [ih _ (by simp [ne]),List.flatMap_cons,List.append_assoc]

/-- The special case on the first code point is equivalent to testing
the output for emptiness on every iteration of the algorithm. -/
theorem escape_loop (s : JSString) :
    escape s = (UTF16.stringToCodePoints s).foldl step [] := by
  unfold escape
  cases UTF16.stringToCodePoints s with
  | nil => rfl
  | cons p ps =>
    rw [List.foldl_cons,nonempty_accumulator]
    · simp [step]
    · simp only [step,List.isEmpty_nil,Bool.true_and,List.nil_append]
      split
      · exact List.cons_ne_nil _ _
      exact encoded_nonempty p

theorem protect_leading :
    escape ⟨[48,49,97],by decide⟩ = [92,120,51,48,49,97] ∧
    escape ⟨[90,90],by decide⟩ = [92,120,53,97,90] ∧
    escape ⟨[97,98],by decide⟩ = [92,120,54,49,98] := by decide

theorem slash_syntax_and_punctuation :
    escape ⟨[47,94,46,92,45,34,32],by decide⟩ =
      [92,47,92,94,92,46,92,92,92,120,50,100,92,120,50,50,92,120,50,48] := by decide

theorem controls :
    escape ⟨[8,9,10,11,12,13,0],by decide⟩ =
      [8,92,116,92,110,92,118,92,102,92,114,0] := by decide

theorem line_separator_and_surrogates :
    escape ⟨[8232,55357,56832,55296,65,56320],by decide⟩ =
      [92,117,50,48,50,56,55357,56832,92,117,100,56,48,48,65,92,117,100,99,48,48] := by decide

theorem escape_preserves_matches {slots : Slots} {escaped : JSString}
    (valid : EscapePattern slots escaped) :
    ∃ tree, Escape.parses slots escaped tree ∧ ∀ s i,
      matchAt slots s i = matchAt {slots with source := escaped, pattern := tree} s i := by
  obtain ⟨_,_,_,tree,parsed,⟨matcher,h₁,h₂⟩,_⟩ := valid
  refine ⟨tree,parsed,fun s i => ?_⟩
  change compile tree slots.annexB
    {slots with source := escaped,pattern := tree}.record = some matcher at h₂
  simp only [matchAt,h₁,h₂]

def dot : JSString := ⟨[46],by decide⟩

def lexicalDot : Parse {} .RegularExpressionLiteral [] (input [47,46,47]) := by
  refine Derivation.call (part := input [47,46,47]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine .chars (ps := [47]) (ts := input [46,47]) rfl ?_
  refine Derivation.call (part := input [46]) (ts := input [47]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [47]) (ts := []) rfl ?_)
  · refine Derivation.call (part := input [46]) (ts := input [47])
      (r := ⟨[],_,.exclude [[42],[92],[47],[91]]⟩) (.head _) (by simp) ?_ rfl ?_
    · refine Derivation.call (part := input [46]) (ts := input [47])
        (r := ⟨[],_,.exclude [[10],[13],[8232],[8233]]⟩) (.head _) (by simp) ?_ rfl .done
      refine Derivation.call (part := input [46]) (ts := input [47]) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) (.char (p := 46) rfl .done) rfl .done
    · refine Derivation.call (part := []) (ts := input [47]) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) .done rfl .done
  · refine Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl .done

open PatternGrammar

def parsedDot : Parse (config false false true 0) .Pattern (arguments false false true)
    (input [46]) := by
  iterate 2 refine Derivation.call (part := input [46]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [46]) (ts := [])
    (r := ⟨[],[.call .Alternative [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups],
      .call .Term [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := []) (ts := input [46]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl ?_
  refine Derivation.call (part := input [46]) (ts := [])
    (r := ⟨[],[.call .Atom [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [46]) (ts := []) (r := ⟨[],[.chars [46]],.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := [46]) (ts := []) rfl .done) rfl .done

def dotSlots : Slots := ⟨dot,JSString.empty,root parsedDot,false⟩

theorem dot_escapes_to_itself : EscapePattern dotSlots dot := by
  have priority : ordered parsedDot := by
    simp only [parsedDot,ordered,firstMatch]
    repeat' first | constructor | intro h; contradiction | exact True.intro
  have parsed : Escape.parses dotSlots dot (root parsedDot) := by
    exact ⟨0,parsedDot,ordered_recursively _ priority,rfl,rfl,rfl⟩
  refine ⟨rfl,parsed,?_,root parsedDot,parsed,?_,[],rfl,rfl⟩
  · exact ⟨lexicalDot,rfl,rfl⟩
  · exact ⟨compilePattern dotSlots.record (matchSequence emptyMatcher
      (dotMatcher dotSlots.record)),rfl,rfl⟩

theorem decoded_roundtrip (s : JSString) :
    fromUnits ((UTF16.stringToCodePoints s).flatMap UTF16.encode) = some s := by
  rw [UTF16.stringToCodePoints,List.flatMap_map,UTF16.scan_roundtrip]
  simp [fromUnits,s.property]

/-- Every admissible escaped body has an actual literal parse whose
two RegExpCreate arguments recover precisely the proposed source and
the original flags, even for lone surrogates. -/
theorem literal_arguments {slots : Slots} {escaped : JSString}
    (ok : EscapePattern slots escaped) :
    ∃ d : Parse {} .RegularExpressionLiteral [] (input ([47] ++ UTF16.stringToCodePoints escaped
      ++ [47] ++ UTF16.stringToCodePoints slots.flags)),
      (root d).regExpLiteral = some (escaped,slots.flags) := by
  obtain ⟨d,body,flags⟩ := ok.2.2.1
  refine ⟨d,?_⟩
  obtain ⟨⟨b,f⟩,read,rfl⟩ := Option.map_eq_some_iff.mp body
  simp only [flagText,read,Option.map_some,Option.some.injEq] at flags
  simp [Node.regExpLiteral,read,flags,decoded_roundtrip]

end Checks.RegExpEscape
