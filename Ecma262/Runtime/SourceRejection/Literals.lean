module

public import Ecma262.Grammar.RegExpLiteral

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceRejection
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- A sufficient condition for positive lexical width. Only nonterminals
on the mandatory path through RegularExpressionBody are needed. -/
private def positive : Atom → Bool
  | .char _ => true
  | .chars ns => !ns.isEmpty
  | .call nt _ => [NT.RegularExpressionBody,.RegularExpressionFirstChar,
      .RegularExpressionNonTerminator,.SourceCharacter,.RegularExpressionClass,
      .RegularExpressionBackslashSequence].contains nt
  | _ => false

private theorem positive_rule (rule : r ∈ productions c nt)
    (pos : positive (.call nt args) = true) : r.rhs.any positive = true := by
  have all : (productions c nt).all (fun r => r.rhs.any positive) = true := by
    simp [positive] at pos
    rcases pos with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact List.all_eq_true.mp all r rule

private theorem shorter (d : Derivation c g env atoms ts rest) : rest.length ≤ ts.length := by
  obtain ⟨part,rfl⟩ := d.suffix
  simp

private theorem consume (d : Derivation c (productions c) env atoms ts rest) :
    atoms.any positive = true → rest.length < ts.length := by
  induction d with
  | done => simp
  | @chars _ _ _ _ _ ps h next ih =>
    have le := shorter next
    cases ps with
    | nil => simpa [positive,← h,input] using ih
    | cons => simp [input]; omega
  | char _ next _ | word _ next _ | token _ next _ _ =>
    have le := shorter next
    simp only [List.length_cons]
    omega
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih
  | take _ ih =>
    simp only [List.any_cons,Bool.or_eq_true] at ih ⊢
    exact fun h => ih (.inr (by simpa [positive] using h))
  | call rule _ _ _ next sub ih =>
    have le := shorter next
    rw [List.any_cons,Bool.or_eq_true]
    rintro (head|tail)
    · exact Nat.lt_of_le_of_lt le (sub (positive_rule rule head))
    · have := ih tail
      rw [List.length_append]
      omega

private theorem split_input {xs : Source} {as bs : Grammar.Stream}
    (eq : input xs = as ++ bs) : ∃ ys zs, xs = ys ++ zs ∧ input ys = as ∧ input zs = bs :=
  List.map_eq_append_iff.mp eq

/-- Every lexical derivation of a literal token yields an extractable
body and flags, including malformed *patterns* and malformed *flags*. -/
theorem matched (t : Token)
    (d : Derivation c (productions c) env [.call .RegularExpressionLiteral args] ts [])
    (eq : input t.text = ts) :
    ∃ body flags, RegExp.literalText (.token .RegularExpressionLiteral t d.forest) =
      some (body,flags) := by
  cases d with
  | @call _ rule _ _ span _ _ _ member _ sub _ next =>
    cases next
    change rule ∈ rulesRegularExpressionLiteral at member
    simp only [rulesRegularExpressionLiteral,List.mem_singleton] at member
    subst rule
    change ∃ body flags, RegExp.literalText (.token .RegularExpressionLiteral t
      [.production .RegularExpressionLiteral span (bindArgs c env args) sub.forest]) =
      some (body,flags)
    generalize es : span ++ [] = all at sub eq
    cases sub with
    | @chars _ _ _ _ _ start h next =>
      cases next with
      | @call _ _ _ _ body _ _ _ member _ dBody _ next =>
        have short := consume dBody (positive_rule (args := []) member rfl)
        cases next with
        | @chars _ _ _ _ _ stop h' next =>
          cases next with
          | @call _ _ _ _ flags _ _ _ _ _ _ _ next =>
            cases next
            have a := Ecma262.Grammar.source_eq_slash start h
            have b := Ecma262.Grammar.source_eq_slash stop h'
            subst start stop
            rw [List.append_nil] at es eq
            obtain ⟨first,xs,txt,left,rest⟩ := split_input eq
            obtain ⟨pattern,ys,rfl,pat,rest⟩ := split_input rest
            obtain ⟨second,mods,rfl,right,modsEq⟩ := split_input rest
            have := Ecma262.Grammar.input_injective left
            have := Ecma262.Grammar.input_injective right
            subst first second body flags
            have ne : pattern.isEmpty = false := by
              cases pattern with
              | nil => exact False.elim (Nat.lt_irrefl _ short)
              | cons => rfl
            refine ⟨pattern,mods,?_⟩
            have spanEq : span = input t.text := by rw [eq]; simpa using es
            simp only [Derivation.forest,RegExp.literalText,RegExp.lexicalLiteralText,Node.span,
              spanEq,Ecma262.Grammar.sourceText_input,ne,txt]
            simp; rfl
end Ecma262.Runtime.SourceRejection
