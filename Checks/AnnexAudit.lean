import Checks.PatternParameters
import Ecma262.RegExp.AnnexAudit.Respell
import Ecma262.RegExp.AnnexAudit
import Ecma262.RegExp.AnnexAudit.Counterexample

namespace Checks.AnnexAudit
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.PatternGrammar
open Ecma262.RegExp.AnnexAudit.Priority

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- (?=(a|ab))\1$ uses a BMP lookahead, one capturing group,
a source-ordered disjunction and a decimal backreference. -/
def src : Source := [40,63,61,40,97,124,97,98,41,41,92,49,36]

def params : List Argument := [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]

local macro "branch " part:term " leaving " tail:term : tactic =>
  `(tactic| refine Derivation.call (part := input $part) (ts := input $tail)
    (r := ⟨[],[.call .Alternative params],.always⟩) (.head _) (by simp) ?_ rfl ?_)

local macro "extend " part:term " leaving " tail:term : tactic =>
  `(tactic| refine Derivation.call (part := input $part) (ts := input $tail)
    (r := ⟨[],[.call .Alternative params,.call .Term params],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl ?_)

local macro "emptyAlt " tail:term : tactic =>
  `(tactic| refine Derivation.call (part := []) (ts := input $tail) (r := ⟨[],[],.always⟩)
    (.head _) (by simp) .done rfl ?_)

local macro "annexTerm " idx:term " matching " part:term " leaving " tail:term : tactic =>
  `(tactic| refine Derivation.call (part := input $part) (ts := input $tail)
    (r := rulesTerm_B[$idx]) (by exact List.getElem_mem ..)
    (by
      simp only [rulesTerm_B,List.getElem_cons_succ,List.getElem_cons_zero,List.mem_singleton]
      rintro _ _ ⟨⟩; rfl) ?_ rfl .done)

local macro "atom " idx:term " matching " part:term " leaving " tail:term : tactic =>
  `(tactic| refine Derivation.call (part := input $part) (ts := input $tail)
    (r := rulesExtendedAtom[$idx]) (by exact List.getElem_mem ..)
    (by simp [rulesExtendedAtom]) ?_ rfl .done)

local macro "letter " point:term " leaving " tail:term : tactic =>
  `(tactic| (
    annexTerm 6 matching [$point] leaving $tail
    atom 8 matching [$point] leaving $tail
    refine Derivation.call (part := input [$point]) (ts := input $tail)
      (r := rulesExtendedPatternCharacter[0]) (.head _) (by simp [rulesExtendedPatternCharacter])
      ?_ rfl .done
    exact Derivation.call (part := input [$point]) (ts := input $tail)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) (.char (p := $point) rfl .done) rfl .done))

local macro "innerGroup " point:term : tactic =>
  `(tactic| (
    branch [40,97,124,97,$point,41] leaving [41,92,49,36]
    · extend [40,97,124,97,$point,41] leaving [41,92,49,36]
      · emptyAlt [40,97,124,97,$point,41,41,92,49,36]
        annexTerm 6 matching [40,97,124,97,$point,41] leaving [41,92,49,36]
        atom 4 matching [40,97,124,97,$point,41] leaving [41,92,49,36]
        refine .chars (ps := [40]) (ts := input [97,124,97,$point,41,41,92,49,36]) rfl (.skip ?_)
        refine Derivation.call (part := input [97,124,97,$point]) (ts := input [41,41,92,49,36])
          (r := ⟨[],[.call .Alternative params,.chars [124],.call .Disjunction params],.always⟩)
          (.tail _ (.head _)) (by simp) ?_ rfl (.chars (ps := [41]) (ts := input [41,92,49,36]) rfl .done)
        extend [97] leaving [124,97,$point,41,41,92,49,36]
        · emptyAlt [97,124,97,$point,41,41,92,49,36]
          letter 97 leaving [124,97,$point,41,41,92,49,36]
        refine .chars (ps := [124]) (ts := input [97,$point,41,41,92,49,36]) rfl ?_
        branch [97,$point] leaving [41,41,92,49,36]
        · extend [97,$point] leaving [41,41,92,49,36]
          · extend [97] leaving [$point,41,41,92,49,36]
            · emptyAlt [97,$point,41,41,92,49,36]
              letter 97 leaving [$point,41,41,92,49,36]
            letter $point leaving [41,41,92,49,36]
          exact .done
        exact .done
      exact .done
    exact .chars (ps := [41]) (ts := input [92,49,36]) rfl .done))

local macro "backref" : tactic =>
  `(tactic| (
    annexTerm 6 matching [92,49] leaving [36]
    atom 1 matching [92,49] leaving [36]
    refine .chars (ps := [92]) (ts := input [49,36]) rfl ?_
    refine Derivation.call (part := input [49]) (ts := input [36])
      (r := rulesAtomEscape_B[1]) (by exact List.getElem_mem ..) ?_ ?_ rfl .done
    · simp only [rulesAtomEscape_B,List.getElem_cons_succ,List.getElem_cons_zero,List.mem_singleton]
      rintro _ _ ⟨⟩; rfl
    refine Derivation.call (part := input [49]) (ts := input [36])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [49]) (ts := input [36])
      (r := ⟨[],_,.always⟩) (.head _) (by simp)
      (.chars (ps := [49]) (ts := input [36]) rfl .done) rfl (.skip (.look rfl .done))))

local macro "dollar" : tactic =>
  `(tactic| (
    annexTerm 4 matching [36] leaving []
    exact Derivation.call (part := input [36]) (ts := [])
      (r := ⟨[],[.chars [36]],.always⟩) (.tail _ (.head _)) (by simp)
      (.chars (ps := [36]) (ts := []) rfl .done) rfl .done))

def parsed : Parse cfg .Pattern (arguments false false false) (input src) := by
  refine Derivation.call (part := input src) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  branch src leaving []
  · extend src leaving []
    · extend [40,63,61,40,97,124,97,98,41,41,92,49] leaving [36]
      · extend [40,63,61,40,97,124,97,98,41,41] leaving [92,49,36]
        · emptyAlt src
          annexTerm 4 matching [40,63,61,40,97,124,97,98,41,41] leaving [92,49,36]
          refine Derivation.call (part := input [40,63,61,40,97,124,97,98,41,41]) (ts := input [92,49,36])
            (r := rulesAssertion_B[6]) (by exact List.getElem_mem ..) ?_ ?_ rfl .done
          · simp only [rulesAssertion_B,List.getElem_cons_succ,List.getElem_cons_zero,List.mem_singleton]
            rintro _ _ ⟨⟩; rfl
          refine Derivation.call (part := input [40,63,61,40,97,124,97,98,41,41]) (ts := input [92,49,36])
            (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
          refine .chars (ps := [40,63,61]) (ts := input [40,97,124,97,98,41,41,92,49,36]) rfl ?_
          innerGroup 98
        backref
      dollar
    exact .done
  exact .done

theorem priority : ordered parsed := by
  simp only [parsed,ordered]
  repeat' first | apply And.intro | exact True.intro | exact fun h => Bool.noConfusion h
                | exact certify 0 rfl rfl rfl | exact certify 1 rfl rfl rfl
                | exact certify 4 rfl rfl rfl | exact certify 6 rfl rfl rfl
                | exact certify 8 rfl rfl rfl

theorem accepted_pattern : ParsePattern true src false false (some (root parsed)) := by
  have ok : accepted true false false false src (root parsed) :=
    ⟨1,parsed,ordered_recursively _ priority,rfl,rfl,by decide +kernel⟩
  refine ⟨root parsed,ok,?_⟩
  have unnamed : (root parsed).contains .GroupName = false := by decide +kernel
  simp [unnamed]

def exampleSlots : Slots := ⟨⟨[40,63,61,40,97,124,97,98,41,41,92,49,36],by decide⟩,
  JSString.empty,root parsed,true⟩

theorem authentic : ParsePattern exampleSlots.annexB (text exampleSlots.source false)
    false false (some exampleSlots.pattern) := accepted_pattern

def a : JSString := ⟨[97],by decide⟩
def ab : JSString := ⟨[97,98],by decide⟩

theorem left_capture_replayed :
    matchAt exampleSlots a 0 = some (some ⟨1,[some ⟨0,1⟩]⟩) := by rfl

/-- Even though the other alternative would allow the final dollar
assertion, the successful positive lookahead is never re-entered. -/
theorem no_assertion_backtracking : matchAt exampleSlots ab 0 = some none := by rfl


/-- (?<=(a|aa))\1$ reverses matching direction inside the assertion.
Both alternatives fit at index 2 of "aaa", but only the first allows
the outer backreference to match the one remaining character. -/
def srcBack : Source := [40,63,60,61,40,97,124,97,97,41,41,92,49,36]

def behind : Parse cfg .Pattern (arguments false false false) (input srcBack) := by
  refine Derivation.call (part := input srcBack) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  branch srcBack leaving []
  · extend srcBack leaving []
    · extend [40,63,60,61,40,97,124,97,97,41,41,92,49] leaving [36]
      · extend [40,63,60,61,40,97,124,97,97,41,41] leaving [92,49,36]
        · emptyAlt srcBack
          annexTerm 4 matching [40,63,60,61,40,97,124,97,97,41,41] leaving [92,49,36]
          refine Derivation.call (part := input [40,63,60,61,40,97,124,97,97,41,41]) (ts := input [92,49,36])
            (r := rulesAssertion_B[7]) (by exact List.getElem_mem ..) (by simp [rulesAssertion_B])
            ?_ rfl .done
          refine .chars (ps := [40,63,60,61]) (ts := input [40,97,124,97,97,41,41,92,49,36]) rfl ?_
          innerGroup 97
        backref
      dollar
    exact .done
  exact .done

theorem behind_priority : ordered behind := by
  simp only [behind,ordered]
  repeat' first | apply And.intro | exact True.intro | exact fun h => Bool.noConfusion h
                | exact certify 0 rfl rfl rfl | exact certify 1 rfl rfl rfl
                | exact certify 4 rfl rfl rfl | exact certify 6 rfl rfl rfl
                | exact certify 7 rfl rfl rfl | exact certify 8 rfl rfl rfl

def behindSlots : Slots := ⟨⟨[40,63,60,61,40,97,124,97,97,41,41,92,49,36],by decide⟩,
  JSString.empty,root behind,true⟩

theorem behind_authentic : ParsePattern behindSlots.annexB (text behindSlots.source false)
    false false (some behindSlots.pattern) := by
  have ok : accepted true false false false srcBack (root behind) :=
    ⟨1,behind,ordered_recursively _ behind_priority,rfl,rfl,by decide +kernel⟩
  change ParsePattern true srcBack false false (some (root behind))
  refine ⟨root behind,ok,?_⟩
  have unnamed : (root behind).contains .GroupName = false := by decide +kernel
  simp [unnamed]

def aaa : JSString := ⟨[97,97,97],by decide⟩

theorem backward_prefers_left : matchAt behindSlots aaa 2 = some (some ⟨3,[some ⟨1,2⟩]⟩) := by rfl

theorem backward_commits_before_reference : matchAt behindSlots aaa 1 = some none := by rfl


/-- Ordinary alternation has access to the final assertion as its own
continuation, so it retries the right branch. Compare the same alternatives
inside the positive lookahead above. -/
def plainAlternative : Matcher .bmp .forward :=
  let recd : Record .bmp := {capturingGroupsCount := 1}
  let first := literalMatcher (d := .forward) recd 97
  let second := matchSequence first (literalMatcher recd 98)
  matchSequence (capture 0 (matchTwoAlternatives first second)) (endAssertion recd)

theorem ordinary_choice_retries :
    compilePattern {capturingGroupsCount := 1} plainAlternative [97,98] 0 (by decide) =
      some (.ok ⟨2,by decide,[some ⟨0,2,by decide,by decide⟩]⟩) := rfl

/-- A required zero-width assertion can still set the capture. The same
assertion is skipped when it is optional, by the no-progress check. -/
def repeatLook (minimum : Nat) : Matcher .bmp .forward :=
  let recd : Record .bmp := {capturingGroupsCount := 1}
  let test := capture 0 (literalMatcher (d := .forward) recd 97)
  quantified (lookaround test true) ⟨minimum,some 1,true⟩ 0 1

theorem optional_capture_is_cleared :
    compilePattern {capturingGroupsCount := 1} (repeatLook 0) [97] 0 (by decide) =
      some (.ok ⟨0,by decide,[none]⟩) := by
  apply AnnexAudit.optional_assertion
  intro e h
  cases h

theorem required_capture_survives :
    compilePattern {capturingGroupsCount := 1} (repeatLook 1) [97] 0 (by decide) =
      some (.ok ⟨0,by decide,[some ⟨0,1,by decide,by decide⟩]⟩) := by
  unfold compilePattern runMatcher repeatLook quantified
  rw [repeatMatcher]
  simp [lookaround,runMatcher,capture,literalMatcher,consume,Direction.remaining,
    clearCaptures,canonicalize]
  rw [repeatMatcher]
  rfl

open Ecma262.RegExp.AnnexAudit.Counterexample

theorem recursive_priority_excludes_raw_candidate :
    matchesRule cfg (productions cfg) env (input expression) rulesAssertion_B[6] ∧
    ¬PatternGrammar.Priority.contender cfg (PatternGrammar.Priority.eligible cfg)
      env (input expression) rulesAssertion_B[6] := distinct_tests

open Checks.PatternParameters (web slashK omittedNamedAccepted)

/-- At the Annex B class reference the unsupplied parameter has the
same effect as ~NamedCaptureGroups, even in the second parsing pass. -/
theorem explicit_parameter_keeps_priorities :
    ∃ (p : Parse (web true) .ClassAtomNoDash [.pass .UnicodeMode] slashK)
      (q : Parse (web true) .ClassAtomNoDash
        [.pass .UnicodeMode,.off .NamedCaptureGroups] slashK),
      recursivelyOrdered p ∧ recursivelyOrdered q ∧ root p = root q := by
  obtain ⟨p,cert⟩ := omittedNamedAccepted (fun _ => false) rfl []
  have ok := ordered_recursively p cert
  obtain ⟨q,eq,same⟩ := AnnexAudit.explicit_named p false (fun _ => rfl)
  exact ⟨p,q,ok,same.mpr ok,eq.symm⟩

end Checks.AnnexAudit
