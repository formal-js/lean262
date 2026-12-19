module

public import Ecma262.Runtime.SourceAgreement.Localization.Repetition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Lexical
open Grammar

theorem sourceCharacter (h : Piece c .SourceCharacter ts xs) :
    ∃ p, ts = one p ∧ xs = [.terminal (one p)] := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesSourceCharacter at m
  cases List.mem_singleton.mp m
  obtain ⟨rest,p,rfl⟩ := d
  generalize eq : ts ++ rest = src at p
  cases p with
  | @char _ _ _ _ _ q _ done =>
    cases done
    exact ⟨q,List.append_cancel_right eq,rfl⟩

theorem Piece.checked (h : Piece c nt ts xs) :
    ∃ r ∈ productions c nt, r.check.holds c (spelling ts) ∧ Matched c clear r.rhs ts xs := by
  obtain ⟨rest,r,m,_,e,d,h⟩ := h
  exact ⟨r,m,e,rest,d,h⟩

namespace Regexp

private def plain (p : CodePoint) :=
  node .RegularExpressionNonTerminator (one p) [node .SourceCharacter (one p) [.terminal (one p)]]

private def quoted (p : CodePoint) :=
  node .RegularExpressionBackslashSequence (input [92,p]) [.terminal (one 92),plain p]

private theorem nonterm (h : Piece c .RegularExpressionNonTerminator ts xs) :
    ∃ p, ts = one p ∧ xs = [node .SourceCharacter (one p) [.terminal (one p)]] := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesRegularExpressionNonTerminator at m
  cases List.mem_singleton.mp m
  obtain ⟨_,rfl,part⟩ := d.only
  obtain ⟨p,rfl,rfl⟩ := sourceCharacter part
  exact ⟨p,rfl,rfl⟩

private theorem ordinary (d : Matched c clear [.call .RegularExpressionNonTerminator []] ts xs) :
    ∃ p, ts = one p ∧ xs = [plain p] := by
  obtain ⟨_,rfl,h⟩ := d.only
  obtain ⟨p,rfl,rfl⟩ := nonterm h
  exact ⟨p,rfl,rfl⟩

private theorem escaped (d : Matched c clear [.call .RegularExpressionBackslashSequence []] ts xs) :
    ∃ p, ts = input [92,p] ∧ xs = [quoted p] := by
  obtain ⟨_,rfl,h⟩ := d.only
  obtain ⟨r,m,_,sub⟩ := h.row
  change r ∈ rulesRegularExpressionBackslashSequence at m
  cases List.mem_singleton.mp m
  obtain ⟨_,_,rfl,rfl,last⟩ := sub.point 92
  obtain ⟨p,rfl,rfl⟩ := ordinary last
  exact ⟨p,rfl,rfl⟩

private theorem classChar (h : Piece c .RegularExpressionClassChar ts xs) :
    (∃ p, ts = one p ∧ xs = [plain p] ∧ p ≠ 92 ∧ p ≠ 93) ∨
    (∃ p, ts = input [92,p] ∧ xs = [quoted p]) := by
  obtain ⟨r,m,check,d⟩ := h.checked
  change r ∈ rulesRegularExpressionClassChar at m
  rcases List.mem_cons.mp m with rfl|n
  · obtain ⟨p,rfl,rfl⟩ := ordinary d
    exact .inl ⟨p,rfl,rfl,by rintro rfl;contradiction,by rintro rfl;contradiction⟩
  · cases List.mem_singleton.mp n
    exact .inr (escaped d)

private theorem classPositive (c : Config) : Positive c .RegularExpressionClassChar := by
  intro _ _ h
  rcases classChar h with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> exact List.cons_ne_nil _ _

private theorem classStop (c : Config) (s : Stream) :
    Stops c .RegularExpressionClassChar (one 93 ++ s) := by
  intro _ _ _ h eq
  rcases classChar h with ⟨_,rfl,_,_,ne⟩|⟨_,rfl,_⟩
  · exact ne (one_eq eq).1.symm
  · cases eq

private theorem classCode (c : Config) : Code c .RegularExpressionClassChar := by
  intro _ _ _ _ s t p q eq
  rcases classChar p with ⟨a,rfl,rfl,l,_⟩|⟨a,rfl,rfl⟩ <;>
    rcases classChar q with ⟨b,rfl,rfl,r,_⟩|⟨b,rfl,rfl⟩
  · cases (one_eq eq).1;exact ⟨rfl,rfl⟩
  · exact (l (one_eq (q := 92) (b := one b ++ t) eq).1).elim
  · exact (r (one_eq (q := 92) (b := one a ++ s) eq.symm).1).elim
  · cases (one_eq (p := a) (q := b) (a := s) (b := t) (List.cons.inj eq).2).1
    exact ⟨rfl,rfl⟩

private theorem bracket (h : Piece c .RegularExpressionClass ts xs) :
    ∃ a sub, ts = one 91 ++ (a ++ one 93) ∧
      xs = [.terminal (one 91),node .RegularExpressionClassChars a sub,.terminal (one 93)] ∧
      Piece c .RegularExpressionClassChars a sub := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesRegularExpressionClass at m
  cases List.mem_singleton.mp m
  obtain ⟨_,_,rfl,rfl,more⟩ := d.point 91
  obtain ⟨_,_,_,_,rfl,rfl,part,tail⟩ := more.call
  obtain ⟨_,_,rfl,rfl,done⟩ := tail.point 93
  obtain ⟨rfl,rfl⟩ := done.empty
  exact ⟨_,_,rfl,rfl,part⟩

theorem bracketCode (c : Config) : Code c .RegularExpressionClass := by
  intro _ _ _ _ s t p q eq
  obtain ⟨_,_,rfl,rfl,l⟩ := bracket p
  obtain ⟨_,_,rfl,rfl,r⟩ := bracket q
  have rep : Repetition c .RegularExpressionClassChars .RegularExpressionClassChar :=
    Repetition.rows rfl
  simp only [List.append_assoc] at eq
  obtain ⟨rfl,rfl⟩ := Repetition.terminated rep (classPositive c) (classCode c) l r
    (classStop c s) (classStop c t) (List.append_cancel_left eq)
  exact ⟨rfl,rfl⟩



def character (initial : Bool) :=
  if initial then NT.RegularExpressionFirstChar else NT.RegularExpressionChar

private theorem form (initial : Bool) (h : Piece c (character initial) ts xs) :
    (∃ p, ts = one p ∧ xs = [plain p] ∧ p ≠ 92 ∧ p ≠ 91 ∧ p ≠ 47) ∨
    (∃ p, ts = input [92,p] ∧ xs = [quoted p]) ∨
    (∃ sub, xs = [node .RegularExpressionClass ts sub] ∧ Piece c .RegularExpressionClass ts sub) := by
  obtain ⟨r,m,ck,d⟩ := h.checked
  cases initial
  · change r ∈ rulesRegularExpressionChar at m
    simp only [rulesRegularExpressionChar,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · obtain ⟨p,rfl,rfl⟩ := ordinary d
      exact .inl ⟨p,rfl,rfl,by rintro rfl;contradiction,by rintro rfl;contradiction,
        by rintro rfl;contradiction⟩
    · exact .inr (.inl (escaped d))
    · exact .inr (.inr d.only)
  · change r ∈ rulesRegularExpressionFirstChar at m
    simp only [rulesRegularExpressionFirstChar,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · obtain ⟨p,rfl,rfl⟩ := ordinary d
      exact .inl ⟨p,rfl,rfl,by rintro rfl;contradiction,by rintro rfl;contradiction,
        by rintro rfl;contradiction⟩
    · exact .inr (.inl (escaped d))
    · exact .inr (.inr d.only)

theorem positive (c : Config) (initial : Bool) : Positive c (character initial) := by
  intro _ _ h
  rcases form initial h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,k⟩
  · exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _
  obtain ⟨_,_,rfl,_⟩ := bracket k
  exact List.cons_ne_nil _ _

theorem stop (c : Config) (s : Stream) : Stops c .RegularExpressionChar (one 47 ++ s) := by
  intro _ _ _ h eq
  rcases form false h with ⟨_,rfl,_,_,_,ne⟩|⟨_,rfl,_⟩|⟨_,_,k⟩
  · exact ne (one_eq eq).1.symm
  · cases eq
  obtain ⟨_,_,rfl,_⟩ := bracket k
  cases eq

theorem charCode (c : Config) (initial : Bool) : Code c (character initial) := by
  intro _ _ _ _ s t p q eq
  rcases form initial p with ⟨a,rfl,rfl,l,u,_⟩|⟨a,rfl,rfl⟩|⟨x,rfl,h⟩ <;>
    rcases form initial q with ⟨b,rfl,rfl,r,v,_⟩|⟨b,rfl,rfl⟩|⟨y,rfl,k⟩
  · cases (one_eq eq).1;exact ⟨rfl,rfl⟩
  · exact (l (one_eq (q := 92) (b := one b ++ t) eq).1).elim
  · obtain ⟨_,_,rfl,_⟩ := bracket k
    rw [List.append_assoc] at eq
    exact (u (one_eq eq).1).elim
  · exact (r (one_eq (q := 92) (b := one a ++ s) eq.symm).1).elim
  · cases (one_eq (p := a) (q := b) (a := s) (b := t) (List.cons.inj eq).2).1
    exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,rfl,_⟩ := bracket k
    cases eq
  · obtain ⟨_,_,rfl,_⟩ := bracket h
    rw [List.append_assoc] at eq
    exact (v (one_eq eq.symm).1).elim
  · obtain ⟨_,_,rfl,_⟩ := bracket h
    cases eq
  · obtain ⟨rfl,rfl⟩ := bracketCode c h k eq
    exact ⟨rfl,rfl⟩

end Regexp
end Ecma262.Runtime.SourceAgreement.Localization.Lexical
