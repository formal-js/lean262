module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.Quantified

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic.Grouped.Legacy
open Grammar PatternGrammar AnnexMixed
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ts rest : Grammar.Stream}

/-- At the start of a term, '?' is excluded even by the extended
pattern character production. This test has to use its actual
exclusion condition, not only the shape of its right-hand side. -/
private theorem question_atom
    (d : Derives grammar env [.call .ExtendedAtom named] (input [63] ++ ts) rest) : False := by
  obtain ⟨r,mem,sub⟩ := Bound.descend [63] rfl d
  change r ∈ [⟨[],[.call .ExtendedPatternCharacter []],.always⟩] at mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨r,part,rule,eq,_,inside,check⟩ := Notation.alternative_iff.mp sub
  change r ∈ rulesExtendedPatternCharacter at rule
  obtain rfl := List.mem_singleton.mp rule
  have part_eq : part = input [63] := by
    cases Bound.source (p := 63) inside
    exact List.append_cancel_right eq.symm
  rw [part_eq] at check
  contradiction

private theorem question_term
    (d : Derives grammar env [.call .Term pass] (input [63] ++ ts) rest) : False := by
  obtain ⟨r,mem,sub⟩ := Bound.descend [63] rfl d
  change r ∈ [rulesTerm_B[5],rulesTerm_B[6]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · obtain ⟨_,atom,_⟩ := (Chart.Body.cons_iff _).mp sub
    exact question_atom atom
  · exact question_atom sub

private theorem alternative_body {r : Rule} (rule : r ∈ rulesAlternative)
    (d : Chart.D grammar ρ rhs tokens rest) (body : rhs = r.rhs)
    (base : ρ = env) (eq : tokens = input [63] ++ ts) :
    rest = input [63] ++ ts := by
  induction d generalizing r
  all_goals simp only [rulesAlternative,List.mem_cons,List.not_mem_nil,or_false] at rule
  case done => exact eq
  case call member _ nested _ next ih _ =>
    rcases rule with rfl|rfl <;> cases body
    subst_vars
    have endpoint := ih member rfl (binding rfl) eq
    subst_vars
    exact False.elim (question_term ⟨next⟩)
  all_goals rcases rule with rfl|rfl <;> cases body

private theorem question_alt
    (d : Derives grammar env [.call .Alternative pass] (input [63] ++ ts) rest) :
    rest = input [63] ++ ts := by
  obtain ⟨r,_,mem,_,_,⟨sub⟩,_⟩ := Notation.alternative_iff.mp d
  exact alternative_body mem sub rfl (binding rfl) rfl

private theorem mismatch {n : Nat} (notQuestion : n ≠ 63)
    (d : Derives grammar env [.chars [n]] (input [63] ++ ts) rest) : False := by
  obtain ⟨ps,e,h⟩ := Notation.chars_iff.mp d
  rcases ps with _|⟨q,_|⟨r,rs⟩⟩ <;> simp [input] at h e
  rw [← e.1] at h
  exact notQuestion h.symm

private theorem question_disj
    (d : Derives grammar env [.call .Disjunction assertArgs] (input [63] ++ ts) rest) :
    rest = input [63] ++ ts := by
  obtain ⟨r,_,mem,_,_,sub,_⟩ := Notation.alternative_iff.mp d
  rw [binding (args := assertArgs) rfl] at sub
  change r ∈ rulesDisjunction at mem
  simp only [rulesDisjunction,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact question_alt sub
  · obtain ⟨_,first,more⟩ := (Chart.Body.cons_iff _).mp sub
    cases question_alt first
    obtain ⟨_,bar,_⟩ := (Chart.Body.cons_iff _).mp more
    exact False.elim (mismatch (n := 124) (by decide) bar)

private theorem no_specifier
    (d : Derives grammar env [.call .GroupSpecifier [.off .UnicodeMode]]
      (input [63,58] ++ ts) rest) : False := by
  obtain ⟨r,_,mem,_,_,sub,_⟩ := Notation.alternative_iff.mp d
  change r ∈ rulesGroupSpecifier at mem
  obtain rfl := List.mem_singleton.mp mem
  rw [binding (args := [.off .UnicodeMode]) rfl] at sub
  obtain ⟨_,q,name⟩ := (Chart.Body.cons_iff _).mp sub
  cases Bound.one 63 (ts := input [58] ++ ts) q
  obtain ⟨r,mem,_⟩ := Bound.descend [58] rfl name
  change r ∈ [] at mem
  cases mem

private theorem no_capture (tail : Grammar.Stream) :
    ¬matchesRule grammar (productions grammar) env
      (input [40,63,58] ++ tail) rulesExtendedAtom[4] := by
  rintro ⟨_,_,_,_,_,body⟩
  change Derives grammar env [.chars [40],.opt (.call .GroupSpecifier [.off .UnicodeMode]),
    .call .Disjunction assertArgs,.chars [41]] _ _ at body
  obtain ⟨_,left,rest⟩ := (Chart.Body.cons_iff _).mp body
  cases Bound.one 40 (ts := input [63,58] ++ tail) left
  obtain ⟨_,⟨maybe⟩,more⟩ := (Chart.Body.cons_iff _).mp rest
  cases maybe with
  | take yes => exact no_specifier ⟨yes⟩
  | skip no =>
    cases no
    obtain ⟨_,inner,right⟩ := (Chart.Body.cons_iff _).mp more
    cases question_disj (ts := input [58] ++ tail) inner
    exact mismatch (n := 41) (ts := input [58] ++ tail) (by decide) right

/-- The capturing group ranked before the group with modifiers can
neither read a group name nor start its disjunction on '?:'. -/
theorem group_first (tail : Grammar.Stream) :
    firstMatch grammar (productions grammar) env .ExtendedAtom
      (input [40,63,58] ++ tail) rulesExtendedAtom[5] := by
  intro _
  refine ⟨rulesExtendedAtom.take 5,rulesExtendedAtom.drop 6,rfl,?_⟩
  intro prior mem
  have earlier : prior ∈ rulesExtendedAtom.take 4 ∨ prior = rulesExtendedAtom[4] := by
    change prior ∈ rulesExtendedAtom.take 4 ++ [rulesExtendedAtom[4]] at mem
    simpa only [List.mem_append,List.mem_singleton] using mem
  rcases earlier with old|rfl
  · exact Bound.exclude (List.all_eq_true.mp (show (rulesExtendedAtom.take 4).all
      (Bound.absent (([40,63,58] : Source).map Fin.val)) from rfl) prior old)
  · exact no_capture tail

theorem term_first (tail : Grammar.Stream) :
    firstMatch grammar (productions grammar) env .Term
      (input [40,63,58] ++ tail) rulesTerm_B[5] := by
  intro _
  refine ⟨rulesTerm_B.take 5,rulesTerm_B.drop 6,rfl,?_⟩
  intro prior mem
  have earlier : prior ∈ rulesTerm_B.take 4 ∨ prior = rulesTerm_B[4] := by
    change prior ∈ rulesTerm_B.take 4 ++ [rulesTerm_B[4]] at mem
    simpa only [List.mem_append,List.mem_singleton] using mem
  rcases earlier with old|rfl
  · exact Bound.exclude (List.all_eq_true.mp (show (rulesTerm_B.take 4).all
      (Bound.absent (([40,63,58] : Source).map Fin.val)) from rfl) prior old)
  · rintro ⟨_,_,_,_,_,body⟩
    change Derives grammar env [.call .Assertion assertArgs] _ _ at body
    obtain ⟨r,mem,_⟩ := Bound.descend [40,63,58] rfl body
    change r ∈ [] at mem
    cases mem

private theorem no_quantified (tail : Grammar.Stream) :
    ¬matchesRule grammar (productions grammar) env
      (input [92,117,50,48,50,57,41] ++ tail) rulesTerm_B[5] := by
  rintro ⟨_,_,_,_,_,d⟩
  change Derives grammar env [.call .ExtendedAtom named,.call .Quantifier []] _ _ at d
  obtain ⟨_,a,b⟩ := (Chart.Body.cons_iff _).mp d
  rcases Bound.atom (p := 50) (q := 48) (u := 50) (v := 57) (ts := input [41] ++ tail) a
    with rfl|rfl|rfl
  · exact Bound.no_quant (p := 117) (ts := input [50,48,50,57,41] ++ tail) (by decide) b
  · exact Bound.no_quant (p := 50) (ts := input [48,50,57,41] ++ tail) (by decide) b
  · exact Bound.no_quant (p := 41) (ts := tail) (by decide) b

/-- The group-closing parenthesis prevents the outer braces from
quantifying the second inner escape, even for the shorter Annex B
derivations of that escape. -/
theorem second_term (tail : Grammar.Stream) :
    firstMatch grammar (productions grammar) env .Term
      (input [92,117,50,48,50,57,41] ++ tail) rulesTerm_B[6] := by
  intro _
  refine ⟨rulesTerm_B.take 6,[],rfl,?_⟩
  intro prior mem
  have earlier : prior ∈ rulesTerm_B.take 5 ∨ prior = rulesTerm_B[5] := by
    change prior ∈ rulesTerm_B.take 5 ++ [rulesTerm_B[5]] at mem
    simpa only [List.mem_append,List.mem_singleton] using mem
  rcases earlier with old|rfl
  · exact Bound.exclude (List.all_eq_true.mp (show (rulesTerm_B.take 5).all
      (Bound.absent (([92,117,50,48,50,57,41] : Source).map Fin.val)) from rfl) prior old)
  · exact no_quantified tail

end Ecma262.RegExp.Reader.Respell.Periodic.Grouped.Legacy
