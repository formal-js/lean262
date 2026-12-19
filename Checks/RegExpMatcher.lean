import Ecma262.RegExp.Input
import Ecma262.Runtime.Descriptor

namespace Checks.RegExpMatcher
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.PatternGrammar
open Ecma262.Runtime (lit)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def params : List Argument :=
  [.pass .UnicodeMode, .pass .UnicodeSetsMode, .pass .NamedCaptureGroups]

/- Each call retains the actual suffix of the pattern. In particular the
   DecimalEscape lookahead below is checked on the remaining source. -/
local macro "extendAlt " part:term " leaving " suffix:term : tactic =>
  `(tactic| refine Derivation.call (part := input $part) (ts := input $suffix)
    (r := ⟨[],[.call .Alternative params, .call .Term params],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done)

local macro "emptyAlt " suffix:term : tactic =>
  `(tactic| refine Derivation.call (part := []) (ts := input $suffix)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl ?_)

local macro "bareAtom " part:term " leaving " suffix:term : tactic =>
  `(tactic| refine Derivation.call (part := input $part) (ts := input $suffix)
    (r := ⟨[],[.call .Atom params],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done)

local macro "initialAlt " part:term " leaving " suffix:term : tactic =>
  `(tactic| refine Derivation.call (part := input $part) (ts := input $suffix)
    (r := ⟨[],[.call .Alternative params, .call .Term params],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl ?_)

local macro "literalTerm " point:term " leaving " suffix:term : tactic =>
  `(tactic| (
    bareAtom [$point] leaving $suffix
    refine Derivation.call (part := input [$point]) (ts := input $suffix)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [$point]) (ts := input $suffix)
      (r := ⟨[],_,.exclude SyntaxCharacter⟩) (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [$point]) (ts := input $suffix)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) (.char (p := $point) rfl .done) rfl .done))

def alternatives : Parse (config false false true 0) .Pattern (arguments false false true)
    (input [97,124,97,98]) := by
  refine Derivation.call (part := input [97,124,97,98]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [97,124,97,98]) (ts := [])
    (r := ⟨[],[.call .Alternative params,.chars [124],.call .Disjunction params],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  initialAlt [97] leaving [124,97,98]
  · emptyAlt [97,124,97,98]
    literalTerm 97 leaving [124,97,98]
  refine .chars (ps := [124]) (ts := input [97,98]) rfl ?_
  refine Derivation.call (part := input [97,98]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  extendAlt [97,98] leaving []
  initialAlt [97] leaving [98]
  · emptyAlt [97,98]
    literalTerm 97 leaving [98]
  literalTerm 98 leaving []

def leftFirst : Slots := ⟨lit "a|ab",lit "",root alternatives,false⟩

theorem alternatives_parse :
    success false (text leftFirst.source false) false false leftFirst.pattern := by
  refine ⟨0,alternatives,ordered_recursively _ ?_,rfl,rfl,rfl⟩
  repeat' first | apply And.intro | exact True.intro | exact fun h => Bool.noConfusion h

theorem left_wins : matchAt leftFirst (lit "ab") 0 = some (some ⟨1,[]⟩) := by rfl

theorem left_offset : matchAt leftFirst (lit "xab") 1 = some (some ⟨2,[]⟩) := by rfl

theorem neither : matchAt leftFirst (lit "bb") 0 = some none := by rfl

local macro "captureTerm " point:term " leaving " suffix:term : tactic =>
  `(tactic| (
    bareAtom [40,$point,41] leaving $suffix
    refine Derivation.call (part := input [40,$point,41]) (ts := input $suffix)
      (r := ⟨[],[.chars [40],.opt (.call .GroupSpecifier [.pass .UnicodeMode]),
        .call .Disjunction params,.chars [41]],.always⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
    refine .chars (ps := [40]) (ts := input ($point :: 41 :: $suffix)) rfl (.skip ?_)
    refine Derivation.call (part := input [$point]) (ts := input (41 :: $suffix))
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl
      (.chars (ps := [41]) (ts := input $suffix) rfl .done)
    extendAlt [$point] leaving (41 :: $suffix)
    emptyAlt ($point :: 41 :: $suffix)
    literalTerm $point leaving (41 :: $suffix)))

local macro "refTerm " suffix:term : tactic =>
  `(tactic| (
    bareAtom [92,49] leaving $suffix
    refine Derivation.call (part := input [92,49]) (ts := input $suffix)
      (r := ⟨[],[.chars [92],.call .AtomEscape [.pass .UnicodeMode,.pass .NamedCaptureGroups]],.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp)
      (.chars (ps := [92]) (ts := input (49 :: $suffix)) rfl ?_) rfl .done
    iterate 2
      refine Derivation.call (part := input [49]) (ts := input $suffix)
        (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [49]) (ts := input $suffix) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [49]) (ts := input $suffix) rfl .done) rfl
      (.skip (.look rfl .done))))

local macro "oneBranch " part:term : tactic =>
  `(tactic| (
    iterate 2
      refine Derivation.call (part := input $part) (ts := [])
        (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    extendAlt $part leaving []))

local macro "captureRef " point:term : tactic =>
  `(tactic| (
    oneBranch [40,$point,41,92,49]
    initialAlt [40,$point,41] leaving [92,49]
    · emptyAlt [40,$point,41,92,49]
      captureTerm $point leaving [92,49]
    refTerm []))

def ref : Parse (config false false true 1) .Pattern (arguments false false true)
    (input [40,97,41,92,49]) := by captureRef 97

def repeated : Slots := ⟨lit "(a)\\1",lit "",root ref,false⟩

theorem repeated_parse :
    success false (text repeated.source false) false false repeated.pattern := by
  refine ⟨1,ref,ordered_recursively _ ?_,rfl,rfl,rfl⟩
  repeat' first | apply And.intro | exact True.intro | exact fun h => Bool.noConfusion h

theorem ref_equal : matchAt repeated (lit "xaa") 1 = some (some ⟨3,[some ⟨1,2⟩]⟩) := by rfl
theorem ref_differs : matchAt repeated (lit "ab") 0 = some none := by rfl
theorem ref_fold : matchAt {repeated with flags := lit "i"} (lit "aA") 0 =
    some (some ⟨2,[some ⟨0,1⟩]⟩) := by rfl

def refAstral : Parse (config false true true 1) .Pattern (arguments true false true)
    (input [40,0x1D11E,41,92,49]) := by captureRef 0x1D11E

def astral : Slots := ⟨lit "(𝄞)\\1",lit "u",root refAstral,false⟩

theorem astral_parse : success false (text astral.source true) true false astral.pattern := by
  refine ⟨1,refAstral,ordered_recursively _ ?_,rfl,rfl,rfl⟩
  repeat' first | apply And.intro | exact True.intro | exact fun h => Bool.noConfusion h

theorem astral_indices : matchAt astral (lit "😀𝄞𝄞") 2 =
    some (some ⟨6,[some ⟨2,4⟩]⟩) := by rfl

def forwardRef : Parse (config false false true 1) .Pattern (arguments false false true)
    (input [92,49,40,97,41]) := by
  oneBranch [92,49,40,97,41]
  initialAlt [92,49] leaving [40,97,41]
  · emptyAlt [92,49,40,97,41]
    refTerm [40,97,41]
  captureTerm 97 leaving []

def forward : Slots := ⟨lit "\\1(a)",lit "",root forwardRef,false⟩

theorem forward_parse : success false (text forward.source false) false false forward.pattern := by
  refine ⟨1,forwardRef,ordered_recursively _ ?_,rfl,rfl,rfl⟩
  repeat' first | apply And.intro | exact True.intro | exact fun h => Bool.noConfusion h

theorem unset_ref_matches_empty : matchAt forward (lit "a") 0 =
    some (some ⟨1,[some ⟨0,1⟩]⟩) := by rfl

local macro "stringChar " point:term " leaving " suffix:term : tactic =>
  `(tactic| (
    refine Derivation.call (part := input [$point]) (ts := input $suffix)
      (r := ⟨[],_,.exclude ClassSetSyntaxCharacter⟩) (.head _) (by simp) (.look rfl ?_) rfl ?_
    · exact Derivation.call (part := input [$point]) (ts := input $suffix)
        (r := ⟨[],_,.always⟩) (.head _) (by simp) (.char (p := $point) rfl .done) rfl .done))

local macro "stringAlt " part:term " leaving " suffix:term : tactic =>
  `(tactic| (
    refine Derivation.call (part := input $part) (ts := input (124 :: $suffix))
      (r := ⟨[],[.call .NonEmptyClassString []],.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl (.chars (ps := [124]) (ts := input $suffix) rfl ?_)
    refine Derivation.call (part := input $part) (ts := input (124 :: $suffix))
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done))

/- Check all class lookaheads with the suffix of the particular pattern. -/
local macro "stringsTerm " tail:term : tactic =>
  `(tactic| (
    bareAtom [91,92,113,123,97,124,97,98,124,125,93] leaving $tail
    refine Derivation.call (part := input [91,92,113,123,97,124,97,98,124,125,93]) (ts := input $tail)
      (r := ⟨[],[.call .CharacterClass [.pass .UnicodeMode,.pass .UnicodeSetsMode]],.always⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [91,92,113,123,97,124,97,98,124,125,93]) (ts := input $tail)
      (r := ⟨[],_,.always⟩) (.head _) (by simp)
      ?_ rfl .done
    refine Derivation.chars (ps := [91]) (ts := input (92 :: 113 :: 123 :: 97 :: 124 :: 97 :: 98 :: 124 :: 125 :: 93 :: $tail)) rfl ?_
    refine Derivation.look rfl ?_
    refine Derivation.call (part := input [92,113,123,97,124,97,98,124,125]) (ts := input (93 :: $tail))
      (r := ⟨[(.UnicodeSetsMode,true)],[.call .ClassSetExpression []],.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp; rfl) ?_ rfl
        (.chars (ps := [93]) (ts := input $tail) rfl .done)
    refine Derivation.call (part := input [92,113,123,97,124,97,98,124,125]) (ts := input (93 :: $tail))
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [92,113,123,97,124,97,98,124,125]) (ts := input (93 :: $tail))
      (r := ⟨[],[.call .ClassSetOperand [],.opt (.call .ClassUnion [])],.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [92,113,123,97,124,97,98,124,125]) (ts := input (93 :: $tail))
      (r := ⟨[],[.call .ClassStringDisjunction []],.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl (.skip .done)
    refine Derivation.call (part := input [92,113,123,97,124,97,98,124,125]) (ts := input (93 :: $tail))
      (r := ⟨[],_,.always⟩) (.head _) (by simp)
      (.chars (ps := [92,113,123]) (ts := input (97 :: 124 :: 97 :: 98 :: 124 :: 125 :: 93 :: $tail)) rfl ?_) rfl .done
    refine Derivation.call (part := input [97,124,97,98,124]) (ts := input (125 :: 93 :: $tail))
      (r := ⟨[],[.call .ClassString [],.chars [124],.call .ClassStringDisjunctionContents []],.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl (.chars (ps := [125]) (ts := input (93 :: $tail)) rfl .done)
    stringAlt [97] leaving (97 :: 98 :: 124 :: 125 :: 93 :: $tail)
    · stringChar 97 leaving (124 :: 97 :: 98 :: 124 :: 125 :: 93 :: $tail)
      exact .skip .done
    refine Derivation.call (part := input [97,98,124]) (ts := input (125 :: 93 :: $tail))
      (r := ⟨[],[.call .ClassString [],.chars [124],.call .ClassStringDisjunctionContents []],.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    stringAlt [97,98] leaving (125 :: 93 :: $tail)
    · stringChar 97 leaving (98 :: 124 :: 125 :: 93 :: $tail)
      refine .take ?_
      refine Derivation.call (part := input [98]) (ts := input (124 :: 125 :: 93 :: $tail)) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done
      stringChar 98 leaving (124 :: 125 :: 93 :: $tail)
      exact .skip .done
    refine Derivation.call (part := []) (ts := input (125 :: 93 :: $tail)) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := []) (ts := input (125 :: 93 :: $tail)) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl .done))

def strings : Parse (config false true true 0) .Pattern (arguments true true true)
    (input [91,92,113,123,97,124,97,98,124,125,93]) := by
  oneBranch [91,92,113,123,97,124,97,98,124,125,93]
  emptyAlt [91,92,113,123,97,124,97,98,124,125,93]
  stringsTerm []

def longest : Slots := ⟨lit "[\\q{a|ab|}]",lit "v",root strings,false⟩

theorem longest_parse : success false (text longest.source true) false true longest.pattern := by
  refine ⟨0,strings,ordered_recursively _ ?_,rfl,rfl,rfl⟩
  repeat' first | apply And.intro | exact True.intro | exact fun h => Bool.noConfusion h

def wordsSet : CharSet .unicodeSets :=
  (CharSet.string [97]).union ((CharSet.string [97,98]).union (.string []))

theorem longest_compiles : compile longest.pattern longest.annexB longest.record =
    some (compilePattern (m := .unicodeSets) {} (matchSequence emptyMatcher
      (classMatcher {} wordsSet false))) := by rfl

/-- Resolve classical set membership only after proving the exact extension
of this particular parsed class, including its zero-length member. -/
private theorem wordsClass :
    classMatcher (d := .forward) {} wordsSet false =
    fun input x k =>
      ((List.range (Direction.forward.remaining input.length x.index + 1)).reverse).findSome?
        fun width => consume (m := .unicodeSets) (d := .forward) width
          (fun actual => decide (actual = [97] ∨ actual = [97,98] ∨ actual = [])) input x k := by
  funext input x k
  unfold classMatcher
  have mixed : ¬wordsSet.onlyCharacters := by
    intro h
    have := h [97,98] (Or.inr (Or.inl rfl))
    contradiction
  simp only [mixed,ne_eq,not_true_eq_false,or_self,↓reduceIte]
  congr 1
  funext width
  congr 1
  funext actual
  have fold : canonicalize .unicodeSets false = id := by funext c; rfl
  rw [fold]
  classical
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨s,h,hs⟩
    rw [List.map_id, List.map_id] at hs
    exact hs ▸ h
  · exact fun h => ⟨actual,h,rfl⟩

theorem longest_wins : matchAt longest (lit "ab") 0 = some (some ⟨2,[]⟩) := by
  unfold matchAt
  rw [longest_compiles,wordsClass]
  rfl

theorem shorter_word : matchAt longest (lit "ax") 0 = some (some ⟨1,[]⟩) := by
  unfold matchAt
  rw [longest_compiles,wordsClass]
  rfl

theorem empty_word : matchAt longest (lit "") 0 = some (some ⟨0,[]⟩) := by
  unfold matchAt
  rw [longest_compiles,wordsClass]
  rfl

def stringsThenB : Parse (config false true true 0) .Pattern (arguments true true true)
    (input [91,92,113,123,97,124,97,98,124,125,93,98]) := by
  oneBranch [91,92,113,123,97,124,97,98,124,125,93,98]
  initialAlt [91,92,113,123,97,124,97,98,124,125,93] leaving [98]
  · emptyAlt [91,92,113,123,97,124,97,98,124,125,93,98]
    stringsTerm [98]
  literalTerm 98 leaving []

def withB : Slots := ⟨lit "[\\q{a|ab|}]b",lit "v",root stringsThenB,false⟩

theorem withB_parse : success false (text withB.source true) false true withB.pattern := by
  refine ⟨0,stringsThenB,ordered_recursively _ ?_,rfl,rfl,rfl⟩
  repeat' first | apply And.intro | exact True.intro | exact fun h => Bool.noConfusion h

theorem withB_compiles : compile withB.pattern withB.annexB withB.record =
    some (compilePattern (m := .unicodeSets) {}
      (matchSequence (matchSequence emptyMatcher (classMatcher {} wordsSet false))
        (literalMatcher {} 98))) := by rfl

/-- The two-character member consumed all the input, so the trailing
literal forces the class matcher to retry the one-character member. -/
theorem backtrack_one : matchAt withB (lit "ab") 0 = some (some ⟨2,[]⟩) := by
  unfold matchAt
  rw [withB_compiles,wordsClass]
  rfl

theorem backtrack_empty : matchAt withB (lit "b") 0 = some (some ⟨1,[]⟩) := by
  unfold matchAt
  rw [withB_compiles,wordsClass]
  rfl

theorem all_widths_fail : matchAt withB (lit "ax") 0 = some none := by
  unfold matchAt
  rw [withB_compiles,wordsClass]
  rfl

end Checks.RegExpMatcher
