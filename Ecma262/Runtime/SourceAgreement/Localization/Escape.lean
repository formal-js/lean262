module

public import Ecma262.Runtime.SourceAgreement.Localization.Hex

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Lexical
open Grammar

theorem one_eq (h : one p ++ a = one q ++ b) : p = q ∧ a = b := by
  change ⟨[p],false,[]⟩ :: a = ⟨[q],false,[]⟩ :: b at h
  cases h
  exact ⟨rfl,rfl⟩

private theorem delimiter {a b s t : Stream} {d : Token}
    (l : d ∉ a) (r : d ∉ b) (h : a ++ d :: s = b ++ d :: t) : a = b := by
  rcases List.append_eq_append_iff.mp h with ⟨x,rfl,head⟩|⟨x,rfl,head⟩
  · cases x with
    | nil => simp
    | cons x xs =>
      cases (List.cons.inj head).1
      exact (r (by simp)).elim
  · cases x with
    | nil => simp
    | cons x xs =>
      cases (List.cons.inj head).1
      exact (l (by simp)).elim

private theorem form (h : Piece c .UnicodeEscapeSequence ts xs) :
    (∃ a sub, ts = one 117 ++ a ∧
      xs = [.terminal (one 117),node .Hex4Digits a sub] ∧ Piece c .Hex4Digits a sub) ∨
    (∃ a sub, ts = input [117,123] ++ (a ++ one 125) ∧
      xs = [.terminal (input [117,123]),node .CodePoint a sub,.terminal (one 125)] ∧
      Piece c .CodePoint a sub) := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesUnicodeEscapeSequence at m
  rcases List.mem_cons.mp m with rfl|n
  · obtain ⟨_,_,rfl,rfl,tail⟩ := d.point 117
    obtain ⟨_,rfl,part⟩ := tail.only
    exact .inl ⟨_,_,rfl,rfl,part⟩
  · cases List.mem_singleton.mp n
    obtain ⟨ps,_,_,eq,rfl,rfl,tail⟩ := d.chars
    have same : ps = [117,123] := (List.map_inj_right (f := Fin.val)
      (fun _ _ h => Fin.ext h)).mp eq
    subst ps
    obtain ⟨_,_,_,_,rfl,rfl,chunk,more⟩ := tail.call
    obtain ⟨_,_,rfl,rfl,last⟩ := more.point 125
    obtain ⟨rfl,rfl⟩ := last.empty
    exact .inr ⟨_,_,rfl,rfl,chunk⟩

private theorem distinct (p : Piece c .Hex4Digits a xs)
    (eq : one 117 ++ a ++ s = input [117,123] ++ (b ++ one 125) ++ t) : False := by
  obtain ⟨_,_,rfl,ne⟩ := hexStart p
  exact ne (one_eq (p := _) (q := 123) (a := _ ++ s) (b := b ++ one 125 ++ t)
    (List.cons.inj eq).2).1

/-- In a four-digit escape the first hex digit cannot be an opening
brace. In a braced escape only the closing brace can end the digit
sequence. The proof allows arbitrary input after either match. -/
theorem escape (c : Config) : Code c .UnicodeEscapeSequence := by
  intro _ _ _ _ s t p q eq
  rcases form p with ⟨a,u,rfl,rfl,h⟩|⟨a,u,rfl,rfl,h⟩ <;>
    rcases form q with ⟨b,v,rfl,rfl,k⟩|⟨b,v,rfl,rfl,k⟩
  · obtain ⟨rfl,rfl⟩ := hexFour c h k (s := s) (t := t) (List.cons.inj eq).2
    exact ⟨rfl,rfl⟩
  · exact (distinct h eq).elim
  · exact (distinct k eq.symm).elim
  · have same : a ++ one 125 ++ s = b ++ one 125 ++ t :=
      (List.cons.inj (List.cons.inj eq).2).2
    rw [List.append_assoc,List.append_assoc] at same
    have shared := delimiter (s := s) (t := t) (pointEnd h) (pointEnd k) same
    subst b
    cases pointUnique c h k
    exact ⟨rfl,rfl⟩

end Ecma262.Runtime.SourceAgreement.Localization.Lexical
