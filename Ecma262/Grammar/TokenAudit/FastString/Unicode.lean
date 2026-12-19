module

public import Ecma262.Grammar.TokenAudit.FastString.Widths

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastString
open TriviaAudit (seq singleton)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {src rest ds : Source} {q : CodePoint} {n : Nat}

theorem hex_present (quote : Quote q)
    (read : lexical c (charNT q) (92::120::src) rest) : hexWidth src = some 2 := by
  rw [x quote,seq] at read
  obtain ⟨_,first,second⟩ := read
  obtain ⟨_,rfl,h⟩ := digit_span first
  obtain ⟨_,rfl,k⟩ := digit_span second
  simp [hexWidth,h,k]

private theorem fixedFour (read : lexical c .Hex4Digits src rest) :
    unicodeWidth src = some 4 ∧ src = src.take 4 ++ rest ∧ (src.take 4).length = 4 := by
  rw [singleton (body := [.call .HexDigit [],.call .HexDigit [],
    .call .HexDigit [],.call .HexDigit []]) rfl,seq] at read
  obtain ⟨_,h,k⟩ := read
  obtain ⟨a,rfl,ha⟩ := digit_span h
  obtain ⟨_,h2,k2⟩ := (seq _).mp k
  obtain ⟨b,rfl,hb⟩ := digit_span h2
  obtain ⟨_,h3,k3⟩ := (seq _).mp k2
  obtain ⟨d,rfl,hd⟩ := digit_span h3
  obtain ⟨e,rfl,he⟩ := digit_span k3
  refine ⟨?_,rfl,rfl⟩
  rw [unicodeWidth.eq_def]
  split
  · rename_i eq; cases eq; contradiction
  · rename_i eq; cases eq; simp [ha,hb,hd,he]
  · rename_i no; exact (no a b d e rest rfl).elim

theorem unicode_span (read : lexical c .UnicodeEscapeSequence (117::src) rest) :
    ∃ chunk : Source, src = chunk ++ rest ∧ unicodeWidth src = some chunk.length := by
  rw [←u_iff (q := 34) (by left;rfl),u (by left;rfl)] at read
  rcases read with h|⟨ds,rfl,ne,ok,small⟩
  · obtain ⟨yes,eq,len⟩ := fixedFour h
    exact ⟨_,eq,by rw [len,yes]⟩
  · have stop := tokenStop ok rest
    have start : (ds ++ 125::rest).takeWhile hex = ds := by
      have eq := List.takeWhile_append_dropWhile (l := ds ++ 125::rest) (p := hex)
      rw [stop] at eq
      exact List.append_cancel_right eq
    refine ⟨123::(ds ++ [125]),by simp,?_⟩
    rw [unicodeWidth.eq_def]
    simp [start,stop,ne,within_iff.mpr small]

theorem unicode_unique (found : unicodeWidth src = some n) :
    ∀ t, lexical c .UnicodeEscapeSequence (117::src) t ↔ src.drop n = t := by
  have quote : Quote 34 := .inl rfl
  obtain ⟨ds,r,rfl,rfl,one⟩ := unicode_width (c := c) quote found
  intro t
  rw [←u_iff quote,one,List.drop_left]

theorem unicode_exact : unicodeWidth src = some n ↔
    ∃ ds : Source, ds.length = n ∧ ∃ tail, src = ds ++ tail ∧
      lexical c .UnicodeEscapeSequence (117::src) tail := by
  constructor
  · intro found
    have quote : Quote 34 := .inl rfl
    obtain ⟨ds,r,rfl,rfl,one⟩ := unicode_width (c := c) quote found
    exact ⟨ds,rfl,r,rfl,(u_iff quote).mp ((one _).mpr rfl)⟩
  · rintro ⟨ds,rfl,tail,rfl,read⟩
    obtain ⟨chunk,eq,found⟩ := unicode_span read
    cases List.append_cancel_right eq
    exact found

end Ecma262.Grammar.TokenAudit.FastString
