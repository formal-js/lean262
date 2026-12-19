module

public import Ecma262.Grammar.TokenAudit.FastPunctuation.Blocked
public import Ecma262.Grammar.LexicalAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Balance
open Grammar LexicalAudit
open TokenAudit.FastPunctuation

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- TemplateMiddle and TemplateTail may begin with a right brace, but
the mandatory literal suffix is part of the very same lexical token. -/
private def required : List Atom → Nat
  | [] => 0
  | .chars text :: more => text.length + required more
  | _ :: more => required more

private theorem enough (d : Derivation c g env atoms ts rest) :
    required atoms + rest.length ≤ ts.length := by
  induction d with
  | done => simp [required]
  | chars e _ ih =>
    rw [required,← e,List.length_map,List.length_append]
    simp only [input,List.length_map]
    omega
  | char _ _ ih | word _ _ ih | token _ _ _ ih =>
    simp only [required,List.length_cons]; omega
  | call _ _ _ _ _ _ ih =>
    simp only [required,List.length_append]; omega
  | take next ih =>
    rename_i a _ _ _
    simp only [required]
    cases a <;> simp only [required] at ih <;> omega
  | _ => assumption

private def longer : List NT := [.BooleanLiteral,.NullLiteral,.TemplateMiddle,.TemplateTail]

private theorem length_two (h : n ∈ longer)
    (d : Derivation c (productions c) env [.call n args] (input text) []) :
    2 ≤ text.length := by
  have all : longer.all (fun nt => (productions c nt).all fun r => 2 ≤ required r.rhs) = true := by
    rfl
  have rows := List.all_eq_true.mp all _ h
  generalize e : input text = ts at d
  cases d with
  | call rule _ sub _ next =>
    cases next
    have b := of_decide_eq_true (List.all_eq_true.mp rows _ rule)
    have s := enough sub
    rw [←e] at s
    simp only [input,List.length_map] at s
    omega

private theorem safe_mark {p : CodePoint} (mark : p.val ∈ [40,41,123,125]) :
    Safe .regexp p [] := by
  simp only [List.mem_cons,List.not_mem_nil] at mark
  rcases mark with h|h|h|h|bad
  all_goals first | contradiction | skip
  · obtain rfl : p = 40 := Fin.ext h
    exact safe (by decide) rfl
  · obtain rfl : p = 41 := Fin.ext h
    exact safe (by decide) rfl
  · obtain rfl : p = 123 := Fin.ext h
    exact safe (by decide) rfl
  · obtain rfl : p = 125 := Fin.ext h
    exact safe (by decide) rfl

/-- All lexical subgoals of the syntactic grammar are distinct from
bare delimiters, even for derivations with arbitrary grammar arguments. -/
theorem token (ok : syntaxAtoms (.token n args))
    (d : Derivation c (productions c) env [.call n args] (input text) [])
    (w : Nat) (mark : w ∈ [40,41,123,125]) : text.map Fin.val ≠ [w] := by
  intro e
  obtain ⟨p,tail,rfl⟩ := List.exists_cons_of_ne_nil (l := text) (by intro nil; simp [nil] at e)
  obtain ⟨rfl,tailEq⟩ := List.cons.inj e
  obtain rfl := List.map_eq_nil_iff.mp tailEq
  have computed : [NT.IdentifierName,.PrivateIdentifier,.NumericLiteral,.StringLiteral,
      .RegularExpressionLiteral,.BooleanLiteral,.NullLiteral,.TemplateHead,.TemplateMiddle,
      .TemplateTail,.NoSubstitutionTemplate].all (fun nt =>
        longer.contains nt || (excluded .regexp).contains nt) = true := by rfl
  have allowed := List.all_eq_true.mp computed n (List.contains_iff_mem.mp ok)
  rcases Bool.or_eq_true_iff.mp allowed with a|b
  · have h := length_two (List.contains_iff_mem.mp a) d
    contradiction
  · exact impossible (safe_mark mark) d b rfl

end Ecma262.Runtime.DynamicEarlyAudit.Balance
