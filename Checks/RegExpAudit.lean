import Ecma262.RegExp.Input

namespace Checks.RegExpAudit
open Ecma262 Ecma262.Grammar Ecma262.RegExp Ecma262.RegExp.PatternGrammar

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- The first match has already been recorded when a second capture with
the same name appears. This tests the assertion inside BackreferenceMatcher
directly, without assuming a well-formed pattern can reach this state. -/
def two : MatchState 1 := ⟨0,by decide,[some ⟨0,1,by decide,by decide⟩,
                                          some ⟨0,0,by decide,by decide⟩]⟩

def backref : Matcher .bmp .forward :=
  backreferenceMatcher {capturingGroupsCount := 2} [1,2]

/-- Even in the presence of two participating groups the numbered
steps assign the most recently encountered defined capture to r. -/
theorem last_participant :
    runMatcher backref [97] two = some (.ok two) := rfl

theorem invalid_capture_has_no_alternative :
    runMatcher (matchTwoAlternatives (backreferenceMatcher (d := .forward) {} [3])
      emptyMatcher) (m := .bmp) [97] two = some (.error .captureIndex) := rfl

theorem negative_lookahead_does_not_invert_invalid_access :
    runMatcher (lookaround (d := .forward) (backreferenceMatcher (d := .forward) {} [3]) false)
      (m := .bmp) [97] two = some (.error .captureIndex) := rfl

theorem assertion_has_no_final_match (s : JSString) (u : Bool) (e : MatcherAssertion) :
    finishMatch (n := n) s u (some (.error e)) = none ∧
    finishMatch (n := n) s u none = some none := ⟨rfl,rfl⟩

theorem complement_not_inversion (s : CharSet .unicodeSets) (ic neg : Bool) :
    (finishClass ic neg s).invert = false := by cases neg <;> rfl

theorem v_string_outside_single_character_domain :
    ¬(CharSet.string [97,98]).onlyCharacters := by
  intro single
  have := single [97,98] rfl
  contradiction

/-- Annex B replaces Atom by ExtendedAtom for this production, but only
extends the modifier rules for compilation, not for early errors. -/
def source : Source := [40,63,105,45,105,58,41] -- (?i-i:)
def cfg := config true false false 0
def params : List Argument := [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]

local macro "modifierI " suffix:term : tactic =>
  `(tactic| (
    refine Derivation.call (part := input [105]) (ts := input $suffix)
      (r := ⟨[],[.call .RegularExpressionModifiers [],.call .RegularExpressionModifier []],.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl ?_
    · refine Derivation.call (part := []) (ts := input (105 :: $suffix))
        (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl ?_
      exact Derivation.call (part := input [105]) (ts := input $suffix)
        (r := ⟨[],_,.always⟩) (.head _) (by simp)
        (.chars (ps := [105]) (ts := input $suffix) rfl .done) rfl .done))

def parsed : Parse cfg .Pattern (arguments false false false) (input source) := by
  iterate 2 refine Derivation.call (part := input source) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input source) (ts := [])
    (r := ⟨[],[.call .Alternative params,.call .Term params],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := []) (ts := input source)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl ?_
  refine Derivation.call (part := input source) (ts := [])
    (r := rulesTerm_B[6]) (by exact List.getElem_mem ..) ?_ ?_ rfl .done
  · simp only [rulesTerm_B, List.getElem_cons_succ,List.getElem_cons_zero,List.mem_singleton]
    rintro _ _ ⟨⟩
    rfl
  refine Derivation.call (part := input source) (ts := [])
    (r := rulesExtendedAtom[6]) (by exact List.getElem_mem ..) (by simp [rulesExtendedAtom]) ?_ rfl .done
  refine .chars (ps := [40,63]) (ts := input [105,45,105,58,41]) rfl ?_
  modifierI [45,105,58,41]
  refine .chars (ps := [45]) (ts := input [105,58,41]) rfl ?_
  modifierI [58,41]
  refine .chars (ps := [58]) (ts := input [41]) rfl ?_
  refine Derivation.call (part := []) (ts := input [41]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [41]) (ts := []) rfl .done)
  exact Derivation.call (part := []) (ts := input [41]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl .done

theorem no_modifier_early_error : validPattern true (root parsed) = true := by decide +kernel

theorem overlapping_modifiers :
    (updateModifiers (m := .bmp) {ignoreCase := true} [105] [105]).ignoreCase = false ∧
    modifierAssertionsHold (root parsed) = false ∧
    (compile (m := .bmp) (root parsed) true {}).isSome = true := ⟨rfl,rfl,rfl⟩

/- To prove Annex B priority, rule out each earlier alternative on
every prefix of this input. Each entry gives a necessary condition on
the spelling of a nonterminal. Check closure under the generated rules
on all substrings and prove soundness by induction over derivations.
This also covers arbitrarily deep left-recursive derivations. -/
namespace Priority

abbrev Word := List Nat
def sample : Word := source.map Fin.val
def prefixes (xs : Word) : List Word :=
  (List.range (xs.length + 1)).map fun i => xs.take i
def pieces (xs : Word) : List Word :=
  (List.range (xs.length + 1)).flatMap fun i => prefixes (xs.drop i)

theorem prefix_mem {xs ys : Word} (h : xs <+: ys) : xs ∈ prefixes ys := by
  obtain ⟨zs,rfl⟩ := h
  exact List.mem_map.mpr ⟨xs.length,List.mem_range.mpr (by simp; omega),List.take_left⟩

theorem piece_mem {xs ys : Word} (h : xs <:+: ys) : xs ∈ pieces ys := by
  obtain ⟨as,bs,rfl⟩ := h
  refine List.mem_flatMap.mpr ⟨as.length,List.mem_range.mpr (by simp; omega),?_⟩
  rw [List.append_assoc,List.drop_left]
  exact prefix_mem (List.prefix_append ..)

def restrictions : List (NT × (Word → Bool)) :=
  let notQuestion := fun (w : Word) => w.head? != some 63
  let term := fun (w : Word) => !w.isEmpty && notQuestion w
  let impossible := fun (_ : Word) => false
  let mods := fun (w : Word) => w.all [105,109,115].contains
  [(.Disjunction,notQuestion),(.Alternative,notQuestion),(.Term,term),
   (.Atom,term),(.ExtendedAtom,fun w => term w && w != [40]),
   (.PatternCharacter,term),(.ExtendedPatternCharacter,fun w => term w && w != [40]),
   (.SourceCharacter,fun w => w.length == 1),
   (.Quantifier,fun w => w.head? == some 63),
   (.QuantifierPrefix,fun w => w.head? == some 63),
   (.RegularExpressionModifiers,mods),(.RegularExpressionModifier,mods),
   (.Assertion,impossible),(.QuantifiableAssertion,impossible),
   (.InvalidBracedQuantifier,impossible),(.CharacterClass,impossible),
   (.GroupSpecifier,impossible),(.GroupName,impossible)]

def possible (nt : NT) (w : Word) : Bool :=
  restrictions.all fun (tag,check) => tag != nt || check w

def symbol : Atom → Word → Bool
  | .chars text,w | .word text,w => text == w
  | .char _,w => w.length == 1
  | .noLT,w | .look ..,w => w.isEmpty
  | .call nt _,w => possible nt w
  | .token ..,_ => true
  | .opt a,w => w.isEmpty || symbol a w

def body : List Atom → Word → Bool
  | [],w => w.isEmpty
  | a::as,w => (List.range (w.length+1)).any fun i =>
    symbol a (w.take i) && body as (w.drop i)

def closure (entry : NT × (Word → Bool)) : Bool :=
  (pieces sample).all fun w => entry.2 w || (productions cfg entry.1).all fun r =>
    !(r.check.holds cfg w && body r.rhs w)

theorem closed : restrictions.all closure = true := by decide +kernel

theorem close (r : Rule) (mem : r ∈ productions cfg nt)
    (part : w <:+: sample) (ok : r.check.holds cfg w) (hit : body r.rhs w) :
    possible nt w := by
  apply List.all_eq_true.mpr
  rintro ⟨tag,check⟩ h
  by_cases eq : tag = nt
  · subst tag
    have good := List.all_eq_true.mp closed _ h
    have accept := List.all_eq_true.mp good w (piece_mem part)
    rcases Bool.or_eq_true_iff.mp accept with done | no
    · exact Bool.or_eq_true_iff.mpr (.inr done)
    · have bad := List.all_eq_true.mp no r mem
      simp [ok,hit] at bad
  · simp [eq]

theorem cons {a : Atom} {as : List Atom} {w xs : Word}
    (h : w <:+: sample → symbol a w) (t : xs <:+: sample → body as xs) :
    w ++ xs <:+: sample → body (a :: as) (w ++ xs) := by
  intro part
  rw [body]
  refine List.any_eq_true.mpr ⟨w.length,List.mem_range.mpr (by simp; omega),?_⟩
  rw [List.take_left,List.drop_left]
  exact Bool.and_eq_true_iff.mpr ⟨h ((List.prefix_append ..).isInfix.trans part),
    t ((List.suffix_append ..).isInfix.trans part)⟩

theorem optional (h : body (a::as) w) : body (.opt a :: as) w := by
  rw [body] at *
  obtain ⟨i,hi,good⟩ := List.any_eq_true.mp h
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp good
  exact List.any_eq_true.mpr ⟨i,hi,Bool.and_eq_true_iff.mpr
    ⟨Bool.or_eq_true_iff.mpr (.inr l),r⟩⟩

theorem sound (d : Derivation cfg (productions cfg) env rhs ts rest) :
    ∃ w : Word, spelling ts = w ++ spelling rest ∧ (w <:+: sample → body rhs w) := by
  induction d with
  | done => exact ⟨[],rfl,fun _ => rfl⟩
  | @chars _ _ _ _ _ ps eq _ ih =>
    obtain ⟨w,hw,h⟩ := ih
    refine ⟨_,?_,cons (w := ps.map Fin.val) (fun _ => by simp [symbol,eq]) h⟩
    have head := Ecma262.Grammar.spelling_of_input ps
    simp only [spelling,List.flatMap_append,List.append_assoc] at head hw ⊢
    rw [head,hw]
  | word eq _ ih =>
    obtain ⟨w,hw,h⟩ := ih
    refine ⟨_,?_,cons (w := _) (fun _ => by rw [symbol]; exact beq_iff_eq.mpr eq.symm) h⟩
    simp only [spelling,List.flatMap_cons,List.append_assoc] at hw ⊢
    rw [hw]
  | @char _ _ _ _ _ p _ _ ih =>
    obtain ⟨w,hw,h⟩ := ih
    exact ⟨_,by simp [spelling] at *; exact hw,cons (w := [p.val]) (fun _ => rfl) h⟩
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    obtain ⟨w,hw,h⟩ := ih
    exact ⟨_,hw,cons (w := []) (fun _ => rfl) h⟩
  | take _ ih =>
    obtain ⟨w,hw,h⟩ := ih
    exact ⟨_,hw,fun part => optional (h part)⟩
  | @call _ r _ _ part ts _ _ mem _ _ check _ sub tail =>
    obtain ⟨word,eq,first⟩ := sub
    have same : spelling part = word := List.append_cancel_right (by
      simpa only [spelling,List.flatMap_append] using eq)
    subst word
    obtain ⟨w,hw,h⟩ := tail
    refine ⟨_,?_,cons (w := spelling part) (fun p => close r mem p check (first p)) h⟩
    simp only [spelling,List.flatMap_append,List.append_assoc] at *
    rw [hw]
  | @token _ _ _ _ _ _ t _ _ _ tail =>
    obtain ⟨w,hw,h⟩ := tail
    refine ⟨_,?_,cons (w := t.text.map Fin.val) (fun _ => rfl) h⟩
    simp only [spelling,List.flatMap_cons,List.append_assoc] at *
    rw [hw]

def excluded (r : Rule) : Bool :=
  r.conditions.contains (.UnicodeMode,true) || (prefixes sample).all (fun w => !body r.rhs w)

theorem no_match (env : Env) (mode : env .UnicodeMode = false) (r : Rule) (bad : excluded r) :
    ¬matchesRule cfg (productions cfg) env (input source) r := by
  rintro ⟨enabled,part,rest,_,_,⟨d⟩⟩
  rcases Bool.or_eq_true_iff.mp bad with required | absent
  · have on := enabled .UnicodeMode true (List.contains_iff_mem.mp required)
    simp [mode] at on
  · obtain ⟨w,eq,ok⟩ := sound d
    have start : w <+: sample := ⟨spelling rest,by exact eq.symm.trans (Ecma262.Grammar.spelling_of_input source)⟩
    have miss := List.all_eq_true.mp absent _ (prefix_mem start)
    simp [ok start.isInfix] at miss

theorem term : (rulesTerm_B.take 6).all excluded = true := by decide +kernel
theorem extended : (rulesExtendedAtom.take 6).all excluded = true := by decide +kernel

theorem term_first (env : Env) (mode : env .UnicodeMode = false) :
    firstMatch cfg (productions cfg) env .Term (input source) rulesTerm_B[6] := by
  intro _
  exact ⟨rulesTerm_B.take 6,[],rfl,fun r h => no_match env mode r (List.all_eq_true.mp term r h)⟩

theorem extended_first (env : Env) (mode : env .UnicodeMode = false) :
    firstMatch cfg (productions cfg) env .ExtendedAtom (input source) rulesExtendedAtom[6] := by
  intro _
  exact ⟨rulesExtendedAtom.take 6,rulesExtendedAtom.drop 7,rfl,
    fun r h => no_match env mode r (List.all_eq_true.mp extended r h)⟩

end Priority

theorem priority : ordered parsed := by
  simp only [parsed,ordered]
  repeat' first | apply And.intro | exact Priority.term_first _ rfl
                | exact Priority.extended_first _ rfl | exact True.intro
                | exact fun h => Bool.noConfusion h

theorem parses_with_overlap : ParsePattern true source false false (some (root parsed)) := by
  have ok : accepted true false false false source (root parsed) :=
    ⟨0,parsed,ordered_recursively _ priority,rfl,rfl,no_modifier_early_error⟩
  refine ⟨root parsed,ok,?_⟩
  have unnamed : (root parsed).contains .GroupName = false := by decide +kernel
  simp [unnamed]


def conflict : Slots := ⟨⟨[40,63,105,45,105,58,41],by decide⟩,JSString.empty,root parsed,true⟩

theorem conflict_is_not_rejection :
    ¬ParsePattern true (text conflict.source false) false false none :=
  fun rejected => rejected ⟨_,parses_with_overlap⟩

theorem conflict_matches_empty :
    matchAt conflict JSString.empty 0 = some (some ⟨0,[]⟩) := by rfl

open Ecma262.RegExp.Property.Data in
/-- In the pinned CompileToCharSet the lone category returns immediately.
The explicit form first applies MaybeSimpleCaseFolding. Complementing
afterwards makes the distinction observable on lowercase ASCII a. -/
theorem negated_uppercase_in_vi :
    ∃ lone explicit : CharSet .unicodeSets,
      propertyEscape .unicodeSets true true (spelling "Lu") = some lone ∧
      propertyEscape .unicodeSets true true (spelling "gc=Lu") = some explicit ∧
      lone.contains 97 ∧ ¬explicit.contains 97 := by
  have short : Property.parse .unicodeSets (spelling "Lu") =
      some (.loneCategory (spelling "Uppercase_Letter")) := by decide +kernel
  have long : Property.parse .unicodeSets (spelling "gc=Lu") =
      some (.named (spelling "General_Category") (spelling "Uppercase_Letter")) := by decide +kernel
  have hits : (category (spelling "Uppercase_Letter")).any (· 65) = true ∧
      (category (spelling "Uppercase_Letter")).any (· 97) = false := by decide +kernel
  obtain ⟨test,found⟩ : ∃ f, category (spelling "Uppercase_Letter") = some f := by
    cases h : category (spelling "Uppercase_Letter") with
    | none => simp [h] at hits
    | some f => exact ⟨f,rfl⟩
  simp only [found,Option.any_some] at hits
  let raw := Property.characters .unicodeSets test
  refine ⟨characterComplement true raw,characterComplement true
    (maybeSimpleCaseFolding true raw),?_,?_,?_,?_⟩
  · have notString : propertyMayContainStrings (spelling "Lu") = false := by decide +kernel
    simp [propertyEscape,short,Property.compile,notString,found,raw]
  · have notString : propertyMayContainStrings (spelling "gc=Lu") = false := by decide +kernel
    simp [propertyEscape,long,Property.compile,notString,Property.namedCharacters,found,raw]
  · exact ⟨rfl,fun h => Bool.noConfusion (hits.2.symm.trans h)⟩
  · intro h
    apply h.2
    exact ⟨[65],hits.1,rfl⟩

end Checks.RegExpAudit
