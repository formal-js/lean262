module

public import Ecma262.Runtime.SourceAgreement.Localization.Escape

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Lexical
open Grammar LexicalAudit

private def unicode (start : Bool) : NT := if start then .UnicodeIDStart else .UnicodeIDContinue
private def property (start : Bool) : Class := if start then .idStart else .idContinue
def letter (start : Bool) : NT := if start then .IdentifierStart else .IdentifierPart

private theorem character (start : Bool) (h : Piece c (unicode start) ts xs) :
    ∃ p, ts = one p ∧ xs = [.terminal (one p)] ∧ (property start).accepts p = true := by
  obtain ⟨r,m,_,d⟩ := h.row
  have row : r.rhs = [.char (property start)] := by
    have eq : productions c (unicode start) = [⟨[],[.char (property start)],.always⟩] := by
      cases start <;> rfl
    rw [eq] at m
    cases List.mem_singleton.mp m
    rfl
  rw [row] at d
  obtain ⟨rest,p,rfl⟩ := d
  generalize eq : ts ++ rest = src at p
  cases p with
  | @char _ _ _ _ _ q ok done =>
    cases done
    exact ⟨q,List.append_cancel_right eq,rfl,ok⟩

private def tree (start : Bool) (p : CodePoint) : List Node :=
  if (property start).accepts p then [node (unicode start) (one p) [.terminal (one p)]]
  else [.terminal (one p)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem direct (start : Bool) (h : Piece c (charGoal start) ts xs) :
    ∃ p, ts = one p ∧ xs = tree start p ∧ p ≠ 92 := by
  obtain ⟨r,m,_,d⟩ := h.row
  have forms : r.rhs = [.call (unicode start) []] ∨ r.rhs = [.chars [36]] ∨
      (start = true ∧ r.rhs = [.chars [95]]) := by
    cases start
    · change r ∈ rulesIdentifierPartChar at m
      simp only [rulesIdentifierPartChar,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · change r ∈ rulesIdentifierStartChar at m
      simp only [rulesIdentifierStartChar,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨rfl,rfl⟩)
  rcases forms with row|row|⟨rfl,row⟩ <;> rw [row] at d
  · obtain ⟨_,rfl,part⟩ := d.only
    obtain ⟨p,rfl,rfl,ok⟩ := character start part
    refine ⟨p,rfl,by simp [tree,ok],?_⟩
    rintro rfl
    have no : (property start).accepts 92 = false := by cases start <;> rfl
    rw [no] at ok;cases ok
  · obtain ⟨_,_,rfl,rfl,done⟩ := d.point 36
    obtain ⟨rfl,rfl⟩ := done.empty
    exact ⟨36,rfl,by cases start <;> rfl, by decide⟩
  · obtain ⟨_,_,rfl,rfl,done⟩ := d.point 95
    obtain ⟨rfl,rfl⟩ := done.empty
    exact ⟨95,rfl,rfl,by decide⟩

private theorem shape (start : Bool) (h : Piece c (letter start) ts xs) :
    (∃ p, ts = one p ∧ xs = [node (charGoal start) (one p) (tree start p)] ∧ p ≠ 92) ∨
    (∃ a sub, ts = one 92 ++ a ∧ xs = [.terminal (one 92),node .UnicodeEscapeSequence a sub] ∧
      Piece c .UnicodeEscapeSequence a sub) := by
  obtain ⟨r,m,_,d⟩ := h.row
  have forms : r.rhs = [.call (charGoal start) []] ∨
      r.rhs = [.chars [92],.call .UnicodeEscapeSequence []] := by
    cases start
    · change r ∈ rulesIdentifierPart at m
      simp only [rulesIdentifierPart,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · change r ∈ rulesIdentifierStart at m
      simp only [rulesIdentifierStart,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
  rcases forms with row|row <;> rw [row] at d
  · obtain ⟨_,rfl,part⟩ := d.only
    obtain ⟨p,rfl,rfl,ne⟩ := direct start part
    exact .inl ⟨_,rfl,rfl,ne⟩
  · obtain ⟨_,_,rfl,rfl,last⟩ := d.point 92
    obtain ⟨_,rfl,part⟩ := last.only
    exact .inr ⟨_,_,rfl,rfl,part⟩

theorem letterPositive (c : Config) (start : Bool) : Positive c (letter start) := by
  intro ts xs h
  rcases shape start h with ⟨p,rfl,_⟩|⟨_,_,rfl,_⟩ <;> exact List.cons_ne_nil _ _

theorem letterCode (c : Config) (start : Bool) : Code c (letter start) := by
  intro _ _ _ _ s t p q eq
  rcases shape start p with ⟨a,rfl,rfl,h⟩|⟨a,u,rfl,rfl,h⟩ <;>
    rcases shape start q with ⟨b,rfl,rfl,k⟩|⟨b,v,rfl,rfl,k⟩
  · cases (one_eq eq).1
    exact ⟨rfl,rfl⟩
  · rw [List.append_assoc] at eq
    exact (h (one_eq eq).1).elim
  · rw [List.append_assoc] at eq
    exact (k (one_eq eq.symm).1).elim
  · obtain ⟨rfl,rfl⟩ := escape c h k (s := s) (t := t) (List.cons.inj eq).2
    exact ⟨rfl,rfl⟩

private theorem names (c : Config) : Chain c .IdentifierName .IdentifierStart .IdentifierPart := by
  intro ts xs h
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesIdentifierName at m
  rcases List.mem_cons.mp m with rfl|n
  · exact .inl d.only
  cases List.mem_singleton.mp n
  obtain ⟨_,_,_,_,rfl,rfl,a,b⟩ := d.call
  obtain ⟨_,rfl,last⟩ := b.only
  exact .inr ⟨_,_,_,_,rfl,rfl,a,last⟩

/-- No bound on the identifier length or the number of hex digits
in a braced escape. This holds before the identifier early errors. -/
theorem identifier (c : Config) : Unique c .IdentifierName :=
  Chain.unique (names c) (letterCode c true) (letterPositive c false) (letterCode c false)

theorem privateIdentifier (c : Config) : Unique c .PrivateIdentifier := by
  intro ts xs ys p q
  obtain ⟨r,m,_,d⟩ := p.row
  obtain ⟨s,n,_,e⟩ := q.row
  change r ∈ rulesPrivateIdentifier at m
  change s ∈ rulesPrivateIdentifier at n
  cases List.mem_singleton.mp m
  cases List.mem_singleton.mp n
  obtain ⟨_,_,rfl,rfl,a⟩ := d.point 35
  obtain ⟨_,_,eq,rfl,b⟩ := e.point 35
  cases List.append_cancel_left eq
  obtain ⟨_,rfl,l⟩ := a.only
  obtain ⟨_,rfl,r⟩ := b.only
  rw [identifier c l r]
/-- The remaining lexical obligations are confined to literals and
template chunks. The classifier keeps the actual token occurrence. -/
def remaining : List NT :=
  [.NumericLiteral,.StringLiteral,.RegularExpressionLiteral,.TemplateHead,
   .TemplateMiddle,.TemplateTail,.NoSubstitutionTemplate]

theorem residual (h : LexicalFork c w) :
    ∃ t ∈ w, ∃ nt ∈ remaining, Fork c nt [] (input t.text) := by
  obtain ⟨t,m,nt,kind,fork⟩ := h
  simp only [TokenCategory,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Unique.noFork (identifier c) _ fork).elim
  · exact (Unique.noFork (privateIdentifier c) _ fork).elim
  · exact ⟨_,m,_,by decide,fork⟩
  · exact ⟨_,m,_,by decide,fork⟩
  · exact ⟨_,m,_,by decide,fork⟩
  · exact (Unique.noFork (booleanLiteral c) _ fork).elim
  · exact (Unique.noFork (nullLiteral c) _ fork).elim
  all_goals exact ⟨_,m,_,by decide,fork⟩
theorem directPositive (c : Config) (start : Bool) : Positive c (charGoal start) := by
  intro ts xs h
  obtain ⟨_,rfl,_⟩ := direct start h
  exact List.cons_ne_nil _ _

theorem directCode (c : Config) (start : Bool) : Code c (charGoal start) := by
  intro _ _ _ _ _ _ p q eq
  obtain ⟨_,rfl,rfl,_⟩ := direct start p
  obtain ⟨_,rfl,rfl,_⟩ := direct start q
  cases (one_eq eq).1
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.SourceAgreement.Localization.Lexical
