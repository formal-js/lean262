module

public import Ecma262.Runtime.SourceAgreement.Localization.Chain

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Lexical
open Grammar

def Bare (c : Config) (nt : NT) :=
  ∀ r ∈ productions c nt, ∃ text, r.rhs = [.chars text]

theorem Bare.unique (h : Bare c nt) : Unique c nt := by
  have shape : ∀ {ts xs}, Piece c nt ts xs → xs = [.terminal ts] := by
    intro ts xs piece
    obtain ⟨r,m,_,p⟩ := piece.row
    obtain ⟨_,eq⟩ := h r m
    rw [eq] at p
    exact p.literal.1
  intro ts xs ys p q
  exact (shape p).trans (shape q).symm

theorem nullLiteral (c : Config) : Unique c .NullLiteral := by
  apply Bare.unique
  intro r m
  change r ∈ rulesNullLiteral at m
  cases List.mem_singleton.mp m
  exact ⟨_,rfl⟩

theorem booleanLiteral (c : Config) : Unique c .BooleanLiteral := by
  apply Bare.unique
  intro r m
  change r ∈ rulesBooleanLiteral at m
  rcases List.mem_cons.mp m with rfl|h
  · exact ⟨_,rfl⟩
  cases List.mem_singleton.mp h
  exact ⟨_,rfl⟩

private theorem digit (h : Piece c .HexDigit ts xs) :
    ∃ p : CodePoint, ts = one p ∧ xs = [.terminal (one p)] ∧ p ≠ 123 ∧ p ≠ 125 := by
  obtain ⟨r,m,_,d⟩ := h.row
  have only : ∃ p : CodePoint, r.rhs = [.chars [p.val]] ∧ p ≠ 123 ∧ p ≠ 125 := by
    change r ∈ rulesHexDigit at m
    simp only [rulesHexDigit,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨48,rfl,by decide,by decide⟩
    · exact ⟨49,rfl,by decide,by decide⟩
    · exact ⟨50,rfl,by decide,by decide⟩
    · exact ⟨51,rfl,by decide,by decide⟩
    · exact ⟨52,rfl,by decide,by decide⟩
    · exact ⟨53,rfl,by decide,by decide⟩
    · exact ⟨54,rfl,by decide,by decide⟩
    · exact ⟨55,rfl,by decide,by decide⟩
    · exact ⟨56,rfl,by decide,by decide⟩
    · exact ⟨57,rfl,by decide,by decide⟩
    · exact ⟨97,rfl,by decide,by decide⟩
    · exact ⟨98,rfl,by decide,by decide⟩
    · exact ⟨99,rfl,by decide,by decide⟩
    · exact ⟨100,rfl,by decide,by decide⟩
    · exact ⟨101,rfl,by decide,by decide⟩
    · exact ⟨102,rfl,by decide,by decide⟩
    · exact ⟨65,rfl,by decide,by decide⟩
    · exact ⟨66,rfl,by decide,by decide⟩
    · exact ⟨67,rfl,by decide,by decide⟩
    · exact ⟨68,rfl,by decide,by decide⟩
    · exact ⟨69,rfl,by decide,by decide⟩
    · exact ⟨70,rfl,by decide,by decide⟩
  obtain ⟨p,eq,l,r⟩ := only
  rw [eq] at d
  obtain ⟨_,_,rfl,rfl,done⟩ := d.point p
  obtain ⟨rfl,rfl⟩ := done.empty
  exact ⟨p,rfl,rfl,l,r⟩

private theorem hexCode (c : Config) : Code c .HexDigit := by
  intro a b xs ys s t x y eq
  obtain ⟨p,rfl,rfl,_,_⟩ := digit x
  obtain ⟨q,rfl,rfl,_,_⟩ := digit y
  have same := (List.append_inj eq rfl).1
  rw [same]
  exact ⟨rfl,rfl⟩

private theorem hexPositive (c : Config) : Positive c .HexDigit := by
  intro ts xs h
  obtain ⟨_,rfl,_⟩ := digit h
  exact List.cons_ne_nil _ _

private theorem digits (c : Config) : Chain c .HexDigits .HexDigit .HexDigit := by
  intro ts xs h
  obtain ⟨r,m,enabled,d⟩ := h.row
  change r ∈ rulesHexDigits at m
  simp only [rulesHexDigits,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact .inl d.only
  · obtain ⟨_,_,_,_,rfl,rfl,left,right⟩ := d.call (by funext p;cases p <;> rfl)
    obtain ⟨_,rfl,last⟩ := right.only
    exact .inr ⟨_,_,_,_,rfl,rfl,left,last⟩
  · have bad := enabled .Sep true (.head _)
    contradiction

private theorem codePoint (h : Piece c .CodePoint ts xs) :
    ∃ sub, xs = [node .HexDigits ts sub] ∧ Piece c .HexDigits ts sub := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesCodePoint at m
  cases List.mem_singleton.mp m
  exact d.only (by funext p;cases p <;> rfl)

theorem pointUnique (c : Config) : Unique c .CodePoint := by
  intro ts xs ys p q
  obtain ⟨_,rfl,d⟩ := codePoint p
  obtain ⟨_,rfl,e⟩ := codePoint q
  rw [Chain.unique (digits c) (hexCode c) (hexPositive c) (hexCode c) d e]

theorem pointEnd (h : Piece c .CodePoint ts xs) : ⟨[125],false,[]⟩ ∉ ts := by
  obtain ⟨_,_,piece⟩ := codePoint h
  have ord : ∀ {us ys}, Piece c .HexDigit us ys → ∀ t ∈ us, t ≠ ⟨[125],false,[]⟩ := by
    intro us ys h t m
    obtain ⟨p,rfl,_,_,ne⟩ := digit h
    cases List.mem_singleton.mp m
    intro eq
    cases eq
    contradiction
  exact fun mem => Chain.alphabet (digits c) (hexPositive c) piece ord ord _ mem rfl

def CodeBody (c : Config) (body : List Atom) :=
  ∀ {a b xs ys s t}, Matched c clear body a xs → Matched c clear body b ys →
    a ++ s = b ++ t → a = b ∧ xs = ys

theorem CodeBody.nil (c : Config) : CodeBody c [] := by
  intro _ _ _ _ _ _ a b _
  obtain ⟨rfl,rfl⟩ := a.empty
  obtain ⟨rfl,rfl⟩ := b.empty
  exact ⟨rfl,rfl⟩

theorem CodeBody.cons (code : Code c nt) (tail : CodeBody c body) :
    CodeBody c (.call nt [] :: body) := by
  intro _ _ _ _ _ _ a b eq
  obtain ⟨_,_,_,_,rfl,rfl,p,s⟩ := a.call
  obtain ⟨_,_,_,_,rfl,rfl,q,t⟩ := b.call
  rw [List.append_assoc,List.append_assoc] at eq
  obtain ⟨rfl,rfl⟩ := code p q eq
  obtain ⟨rfl,rfl⟩ := tail s t (List.append_cancel_left eq)
  exact ⟨rfl,rfl⟩

theorem hexFour (c : Config) : Code c .Hex4Digits := by
  intro _ _ _ _ _ _ p q eq
  obtain ⟨r,m,_,d⟩ := p.row
  obtain ⟨s,n,_,e⟩ := q.row
  change r ∈ rulesHex4Digits at m
  change s ∈ rulesHex4Digits at n
  cases List.mem_singleton.mp m
  cases List.mem_singleton.mp n
  have h : Code c .HexDigit := hexCode c
  exact CodeBody.cons h (CodeBody.cons h (CodeBody.cons h (CodeBody.cons h (CodeBody.nil c)))) d e eq

theorem hexStart (h : Piece c .Hex4Digits ts xs) :
    ∃ p tail, ts = one p ++ tail ∧ p ≠ 123 := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesHex4Digits at m
  cases List.mem_singleton.mp m
  obtain ⟨_,tail,_,_,rfl,_,q,_⟩ := d.call
  obtain ⟨p,rfl,_,l,_⟩ := digit q
  exact ⟨p,tail,rfl,l⟩

end Ecma262.Runtime.SourceAgreement.Localization.Lexical
