module

public import Ecma262.RegExp.Reader.Escape.LeafScope

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite NestedRewrite EscapedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {e ρ : Env} {m : Mode} {c : Config} {k : Context} {root : Node} {r : Rule}
    {part ts op rest : Grammar.Stream}

private theorem class_escape (mem : r ∈ productions c .CharacterClassEscape)
    (d : Chart.D c ρ r.rhs (part ++ rest) rest)
    (site : Site k m root (.production .CharacterClassEscape part ρ d.forest)) (ic : Bool) :
    (compileToCharSet m ic (.production .CharacterClassEscape part ρ d.forest) k.annex).isSome = true := by
  have same := List.append_cancel_right d.forest_span
  have avail := (available_iff.mp site.sets).1
  generalize part ++ rest = start at d
  change _ ∈ rulesCharacterClassEscape at mem
  simp only [rulesCharacterClassEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases d with
    | chars h next =>
      cases next
      all_goals first
      | (rename_i last; cases last; rename_i tail; cases tail; exact avail ic)
      | (simp only [Derivation.forest,List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at same
         subst part
         change (((spelling _).head?).bind (basicClassEscape m ic)).isSome = true
         rw [Node.span,AnnexAudit.Priority.spelled,h]
         rfl)

theorem escape (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ escapeBody ts rest) : Body (.production .Atom part ρ d.forest) := by
  intro k m root path pos site rec' count dir
  cases d with
  | chars _ next =>
    cases next with
    | @call _ _ _ _ span _ _ _ mem _ sub _ tail =>
      cases tail
      rw [UnicodeDisplay.main_rules main (by decide)] at mem
      change _ ∈ rulesAtomEscape at mem
      have atEsc := site.down (i := 1) (sub := .production .AtomEscape span
        (bindArgs c ρ Mixed.Context.atomArgs) sub.forest) rfl
      clear pos
      simp only [Derivation.forest] at site ⊢
      generalize span ++ rest = start at sub
      simp only [rulesAtomEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · cases sub with
        | @call _ _ _ _ number _ _ _ mem _ inner _ after =>
          cases after
          have pos := decimal mem inner
          have le : numeralValue 10 (spelling number) ≤ countLeftCapturingParensWithin root :=
            of_decide_eq_true atEsc.valid_here
          have pair : 0 < numeralValue 10 (spelling number) ∧
              numeralValue 10 (spelling number) ≤ rec'.capturingGroupsCount := ⟨pos,count.symm ▸ le⟩
          change ((do
            guard (0 < numeralValue 10 (spelling number) ∧
              numeralValue 10 (spelling number) ≤ rec'.capturingGroupsCount)
            return backreferenceMatcher (d := dir) rec' [numeralValue 10 (spelling number)]) :
            Option (Matcher m dir)).isSome = true
          simp [guard,pair]
      · cases sub with
        | @call _ _ _ _ cls _ _ _ mem _ inner _ after =>
          cases after
          have atSet := atEsc.down (i := 0) (sub := .production .CharacterClassEscape cls
            (bindArgs c (bindArgs c ρ Mixed.Context.atomArgs) Mixed.Context.single) inner.forest) rfl
          have pass := class_escape mem inner atSet rec'.ignoreCase
          change ((compileToCharSet m rec'.ignoreCase _ k.annex).bind
            (fun s => some (classMatcher (d := dir) rec' s false))).isSome = true
          exact Leaf.bind pass (fun _ => rfl)
      · cases sub with
        | call mem _ inner _ after =>
          cases after
          exact character_match (dir := dir) site.unicode rec' (character main mem inner)
      · cases sub with
        | chars _ next =>
          cases next with
          | @call _ _ _ _ text _ _ _ _ _ name _ after =>
            cases after
            let group := Node.production .GroupName text
              (bindArgs c (bindArgs c ρ Mixed.Context.atomArgs) Mixed.Context.single) name.forest
            have ok : (groupSpecifiersThatMatch root group).any (fun ls => !ls.isEmpty) = true :=
              atEsc.valid_here
            change ((groupSpecifiersThatMatch root group).bind fun matchesList =>
              (matchesList.mapM fun loc => countLeftCapturingParensBefore root loc.path).bind fun ns =>
                some (backreferenceMatcher (d := dir) rec' ns)).isSome = true
            cases found : groupSpecifiersThatMatch root group with
            | none => rw [found] at ok;contradiction
            | some locs =>
              obtain ⟨ns,eq⟩ := indices found
              rw [Option.bind_some,eq];rfl



theorem bracket (d : Chart.D c ρ classBody ts rest) : Body (.production .Atom part ρ d.forest) := by
  intro k m root path pos site rec' count dir
  cases d with
  | @call _ _ _ _ cls _ _ _ _ _ contents _ tail =>
    cases tail
    let node := Node.production .CharacterClass cls
      (bindArgs c ρ [.pass .UnicodeMode,.pass .UnicodeSetsMode]) contents.forest
    have childSite := site.down (i := 0) (sub := node) rfl
    have ready : (compileCharacterClass m rec'.ignoreCase node k.annex).isSome = true :=
      (available_iff.mp childSite.sets).1 rec'.ignoreCase
    change ((compileCharacterClass m rec'.ignoreCase node k.annex).bind fun result =>
      some (classMatcher (d := dir) rec' result.charSet result.invert)).isSome = true
    exact Leaf.bind ready (fun _ => rfl)

theorem raw (d : Chart.D c ρ [.call .PatternCharacter []] (part ++ ts) ts) :
    Body (.production .Atom part ρ d.forest) := by
  obtain ⟨p,rfl,h,_⟩ := original d
  rw [h]
  intro k m root path pos site rec' count dir
  change (characterMatcher (d := dir) rec' p.val).isSome = true
  have uni := site.unicode
  have bound : p.val < (if m == .bmp then 65536 else 1114112) := by
    cases m <;> first | contradiction | exact p.isLt
  rw [characterMatcher,dite_eq_left bound];rfl

end Ecma262.RegExp.Reader.Leaf
