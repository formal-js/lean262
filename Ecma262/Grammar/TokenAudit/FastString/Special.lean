module

public import Ecma262.Grammar.TokenAudit.FastString.Hex

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastString
open TriviaAudit (Reads seq singleton fixed)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {src rest : Source} {p q : CodePoint}

def numeric := [Atom.chars [48],.look false [[.word DecimalDigit]]]

private theorem other (special : [p.val] ∈ [[120],[117]] ++ DecimalDigit) :
    ¬lexical c .CharacterEscapeSequence (p::src) rest ∧
    ¬lexical c .LineTerminatorSequence (p::src) rest := by
  have notSingle : [p.val] ∉ SingleEscapeCharacter := by
    have test : ([[120],[117]] ++ DecimalDigit).all fun n => !(SingleEscapeCharacter.contains n) := by decide
    simpa using List.all_eq_true.mp test _ special
  have notLine : ¬TriviaAudit.Line p := by
    rw [TriviaAudit.line_iff]
    simp [DecimalDigit] at special
    simp;omega
  constructor
  · rw [TriviaAudit.alternatives (show productions c .CharacterEscapeSequence =
      [⟨[],[.call .SingleEscapeCharacter []],.always⟩,⟨[],[.call .NonEscapeCharacter []],.always⟩] from rfl)]
    rintro (a|b)
    · exact notSingle ((singleton_table (nt := .SingleEscapeCharacter) (table := SingleEscapeCharacter)
        rfl rfl).mp a).1
    · obtain ⟨_,eq,bad⟩ := (TriviaAudit.exclude (nt := .NonEscapeCharacter)
        (words := SingleEscapeCharacter ++ DecimalDigit ++ [[120],[117]] ++ [[10],[13],[8232],[8233]]) rfl).mp b
      cases eq
      simp only [List.mem_append] at special bad
      exact bad (special.elim (fun h => .inl (.inr h)) (fun h => .inl (.inl (.inr h))))
  · rw [TriviaAudit.sequence]
    rintro (⟨_,eq,h,_⟩|eq)
    · cases eq;exact notLine h
    · cases eq;exact notLine (by decide)

theorem special (quote : Quote q) (h : [p.val] ∈ [[120],[117]] ++ DecimalDigit) :
    lexical c (charNT q) (92::p::src) rest ↔
      Reads c numeric (p::src) rest ∨ lexical c .LegacyOctalEscapeSequence (p::src) rest ∨
      lexical c .NonOctalDecimalEscapeSequence (p::src) rest ∨ lexical c .HexEscapeSequence (p::src) rest ∨
      lexical c .UnicodeEscapeSequence (p::src) rest := by
  rw [escaped quote,or_iff_left (other h).2]
  constructor
  · intro esc
    obtain ⟨r,_,m,_,_,read,_⟩ := Notation.alternative_iff.mp esc
    change r ∈ rulesEscapeSequence at m
    simp only [rulesEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim ((other h).1 read)
    · exact .inl read
    · exact .inr (.inl read)
    · exact .inr (.inr (.inl read))
    · exact .inr (.inr (.inr (.inl read)))
    · exact .inr (.inr (.inr (.inr read)))
  · rintro (read|read|read|read|read) <;>
      obtain ⟨chunk,eq⟩ := TriviaAudit.suffix read <;>
      apply Notation.alternative_iff.mpr
    · exact ⟨_,input chunk,.tail _ (.head _),by rw [eq];exact List.map_append,rfl,read,rfl⟩
    · exact ⟨_,input chunk,.tail _ (.tail _ (.head _)),by rw [eq];exact List.map_append,rfl,read,rfl⟩
    · exact ⟨_,input chunk,.tail _ (.tail _ (.tail _ (.head _))),by rw [eq];exact List.map_append,rfl,read,rfl⟩
    · exact ⟨_,input chunk,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),
        by rw [eq];exact List.map_append,rfl,read,rfl⟩
    · exact ⟨_,input chunk,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
        by rw [eq];exact List.map_append,rfl,read,rfl⟩

private def blocked (nt : NT) := [NT.LegacyOctalEscapeSequence,.NonZeroOctalDigit,.OctalDigit,
  .ZeroToThree,.FourToSeven,.NonOctalDecimalEscapeSequence,nt]

theorem x (quote : Quote q) : lexical c (charNT q) (92::120::src) rest ↔
    Reads c [.call .HexDigit [],.call .HexDigit []] src rest := by
  have no : ParseFailure.Closed c (blocked .UnicodeEscapeSequence) 120 := rfl
  have zero : ¬Reads c numeric (120::src) rest := by
    intro h
    obtain ⟨_,d,_⟩ := (seq _).mp h
    have bad := List.cons.inj ((TriviaAudit.fixed [48]).mp d)
    exact (by decide : (120 : CodePoint) ≠ 48) bad.1
  rw [special quote (by decide),or_iff_right zero,or_iff_right (ParseFailure.Closed.noLexical no (by decide)),
    or_iff_right (ParseFailure.Closed.noLexical no (by decide)),or_iff_left (ParseFailure.Closed.noLexical no (by decide)),
    singleton (body := [.chars [120],.call .HexDigit [],.call .HexDigit []]) rfl,seq]
  constructor
  · rintro ⟨_,d,more⟩
    cases (TriviaAudit.fixed [120]).mp d
    exact more
  · exact fun more => ⟨_,(TriviaAudit.fixed [120]).mpr rfl,more⟩

theorem u_iff (quote : Quote q) : lexical c (charNT q) (92::117::src) rest ↔
    lexical c .UnicodeEscapeSequence (117::src) rest := by
  have no : ParseFailure.Closed c (blocked .HexEscapeSequence) 117 := rfl
  have zero : ¬Reads c numeric (117::src) rest := by
    intro h
    obtain ⟨_,d,_⟩ := (seq _).mp h
    have bad := List.cons.inj ((TriviaAudit.fixed [48]).mp d)
    exact (by decide : (117 : CodePoint) ≠ 48) bad.1
  rw [special quote (by decide),or_iff_right zero,or_iff_right (ParseFailure.Closed.noLexical no (by decide)),
    or_iff_right (ParseFailure.Closed.noLexical no (by decide)),or_iff_right (ParseFailure.Closed.noLexical no (by decide))]

theorem u (quote : Quote q) : lexical c (charNT q) (92::117::src) rest ↔
    lexical c .Hex4Digits src rest ∨ ∃ xs, src = 123::(xs ++ 125::rest) ∧
      xs ≠ [] ∧ xs.all hex ∧ numeralValue 16 (xs.map Fin.val) ≤ 0x10ffff := by
  rw [u_iff quote,
    TriviaAudit.alternatives (show productions c .UnicodeEscapeSequence = rulesUnicodeEscapeSequence from rfl),
    seq,seq (.chars [117,123])]
  apply or_congr
  · constructor
    · rintro ⟨_,d,more⟩
      cases (TriviaAudit.fixed [117]).mp d
      exact more
    · exact fun more => ⟨_,(TriviaAudit.fixed [117]).mpr rfl,more⟩
  · constructor
    · rintro ⟨_,d,more⟩
      obtain ⟨_,pt,close⟩ := (seq _).mp more
      cases (TriviaAudit.fixed [125]).mp close
      obtain ⟨ds,rfl⟩ := TriviaAudit.suffix pt
      exact ⟨ds,(List.cons.inj ((TriviaAudit.fixed [117,123]).mp d)).2,point.mp pt⟩
    · rintro ⟨ds,rfl,good⟩
      exact ⟨_,(TriviaAudit.fixed [117,123]).mpr rfl,(seq _).mpr ⟨_,point.mpr good,(TriviaAudit.fixed [125]).mpr rfl⟩⟩

end Ecma262.Grammar.TokenAudit.FastString
