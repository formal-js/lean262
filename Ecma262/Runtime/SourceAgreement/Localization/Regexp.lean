module

public import Ecma262.Runtime.SourceAgreement.Localization.RegexpChar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Lexical
open Grammar

namespace Regexp

theorem flags (c : Config) : Unique c .RegularExpressionFlags :=
  Repetition.unique (elem := .IdentifierPartChar) (Repetition.rows rfl) (directPositive c false)
    (directCode c false)

private theorem body (h : Piece c .RegularExpressionBody ts xs) :
    ∃ a b p q, ts = a ++ b ∧
      xs = [node .RegularExpressionFirstChar a p,node .RegularExpressionChars b q] ∧
      Piece c .RegularExpressionFirstChar a p ∧ Piece c .RegularExpressionChars b q := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesRegularExpressionBody at m
  cases List.mem_singleton.mp m
  obtain ⟨_,_,_,_,rfl,rfl,first,more⟩ := d.call
  obtain ⟨_,rfl,last⟩ := more.only
  exact ⟨_,_,_,_,rfl,rfl,first,last⟩

theorem bodyEnd (h : Piece c .RegularExpressionBody a xs)
    (k : Piece c .RegularExpressionBody b ys)
    (eq : a ++ (one 47 ++ s) = b ++ (one 47 ++ t)) : a = b ∧ xs = ys := by
  obtain ⟨_,_,_,_,rfl,rfl,l,x⟩ := body h
  obtain ⟨_,_,_,_,rfl,rfl,r,y⟩ := body k
  rw [List.append_assoc,List.append_assoc] at eq
  obtain ⟨rfl,rfl⟩ := charCode c true l r eq
  have rep : Repetition c .RegularExpressionChars .RegularExpressionChar := Repetition.rows rfl
  obtain ⟨rfl,rfl⟩ := Repetition.terminated rep (positive c false) (charCode c false)
    x y (stop c s) (stop c t) (List.append_cancel_left eq)
  exact ⟨rfl,rfl⟩

private theorem form (h : Piece c .RegularExpressionLiteral ts xs) :
    ∃ a b p q, ts = one 47 ++ (a ++ (one 47 ++ b)) ∧
      xs = [.terminal (one 47),node .RegularExpressionBody a p,
        .terminal (one 47),node .RegularExpressionFlags b q] ∧
      Piece c .RegularExpressionBody a p ∧ Piece c .RegularExpressionFlags b q := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesRegularExpressionLiteral at m
  cases List.mem_singleton.mp m
  obtain ⟨_,_,rfl,rfl,after⟩ := d.point 47
  obtain ⟨_,_,_,_,rfl,rfl,part,tail⟩ := after.call
  obtain ⟨_,_,rfl,rfl,last⟩ := tail.point 47
  obtain ⟨_,rfl,ending⟩ := last.only
  exact ⟨_,_,_,_,rfl,rfl,part,ending⟩

/-- Unique lexical tree, including all character classes, escaped
slashes or closing brackets, and the unbounded sequence of flag
characters. No assumption of a valid regular expression is needed. -/
theorem literal (c : Config) : Unique c .RegularExpressionLiteral := by
  intro ts xs ys p q
  obtain ⟨_,_,_,_,rfl,rfl,l,x⟩ := form p
  obtain ⟨_,_,_,_,eq,rfl,r,y⟩ := form q
  have rest := List.append_cancel_left eq
  obtain ⟨rfl,rfl⟩ := bodyEnd l r rest
  cases List.append_cancel_left (List.append_cancel_left rest)
  rw [flags c x y]

end Regexp

def otherLiterals : List NT :=
  [.NumericLiteral,.StringLiteral,.TemplateHead,.TemplateMiddle,.TemplateTail,.NoSubstitutionTemplate]

theorem other (h : LexicalFork c w) :
    ∃ t ∈ w, ∃ nt ∈ otherLiterals, Fork c nt [] (input t.text) := by
  obtain ⟨t,m,nt,kind,fork⟩ := residual h
  simp only [remaining,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,m,_,by decide,fork⟩
  · exact ⟨_,m,_,by decide,fork⟩
  · exact (Unique.noFork (Regexp.literal c) _ fork).elim
  all_goals exact ⟨_,m,_,by decide,fork⟩

end Ecma262.Runtime.SourceAgreement.Localization.Lexical
