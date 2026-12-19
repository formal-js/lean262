module

public import Ecma262.Grammar.TokenAudit.FastString.Character
public import Ecma262.Grammar.TokenAudit.Punctuation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastString
open TriviaAudit (Reads seq singleton Line line_iff)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {src rest : Source} {p q : CodePoint} {nt : NT}

/-- Character escapes and identity escapes, plus line continuations.
Numeric, hexadecimal and Unicode escapes use separate productions. -/
def simple (p : CodePoint) : Bool := !(48 ≤ p.val && p.val ≤ 57) && p.val != 117 && p.val != 120

private def octal := [NT.LegacyOctalEscapeSequence,.NonZeroOctalDigit,.OctalDigit,.ZeroToThree,
  .FourToSeven,.NonOctalDecimalEscapeSequence]

private theorem no_digits (ok : simple p) : ParseFailure.Closed c octal p := by
  simp [simple] at ok
  change [rulesLegacyOctalEscapeSequence,rulesNonZeroOctalDigit,rulesOctalDigit,
    rulesZeroToThree,rulesFourToSeven,rulesNonOctalDecimalEscapeSequence].all
    (fun rs => rs.all (fun r => ParseFailure.excludesFirst octal p r.rhs)) = true
  simp [octal,rulesLegacyOctalEscapeSequence,rulesNonZeroOctalDigit,rulesOctalDigit,
    rulesZeroToThree,rulesFourToSeven,rulesNonOctalDecimalEscapeSequence,ParseFailure.excludesFirst]
  omega

private theorem escaped_one (ok : simple p) : lexical c .EscapeSequence (p::src) rest ↔
    lexical c .CharacterEscapeSequence (p::src) rest := by
  constructor
  · intro h
    obtain ⟨r,_,mem,_,_,read,_⟩ := Notation.alternative_iff.mp h
    change r ∈ rulesEscapeSequence at mem
    simp only [rulesEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact read
    · obtain ⟨_,zero,_⟩ := (seq _).mp read
      obtain ⟨rfl,_⟩ := List.cons.inj ((TriviaAudit.fixed [48]).mp zero)
      contradiction
    · exact False.elim (ParseFailure.Closed.noLexical (no_digits ok) (nt := .LegacyOctalEscapeSequence)
        (by decide) read)
    · exact False.elim (ParseFailure.Closed.noLexical (no_digits ok) (nt := .NonOctalDecimalEscapeSequence)
        (by decide) read)
    · have closed : ParseFailure.Closed c [.HexEscapeSequence] p := by
        change ((120 != p.val) && true) && true
        simp [simple] at ok; simp; omega
      exact False.elim (ParseFailure.Closed.noLexical closed (by decide) read)
    · have closed : ParseFailure.Closed c [.UnicodeEscapeSequence] p := by
        change ((117 != p.val) && ((117 != p.val) && true)) && true
        simp [simple] at ok; simp; omega
      exact False.elim (ParseFailure.Closed.noLexical closed (by decide) read)
  · intro h
    obtain ⟨part,eq⟩ := TriviaAudit.suffix h
    exact Notation.alternative_iff.mpr ⟨_,input part,.head _,by rw [eq]; exact List.map_append,rfl,h,rfl⟩

theorem singleton_table {table : List (List Nat)}
    (rows : productions c nt = Notation.rows .chars table)
    (size : table.all (fun x => x.length == 1)) :
    lexical c nt (p::src) rest ↔ [p.val] ∈ table ∧ src = rest := by
  rw [TokenAudit.fixed rows]
  constructor
  · rintro ⟨xs,eq,mem⟩
    have len := beq_iff_eq.mp (List.all_eq_true.mp size _ mem)
    rw [List.length_map,List.length_eq_one_iff] at len
    obtain ⟨x,rfl⟩ := len
    cases eq
    exact ⟨mem,rfl⟩
  · rintro ⟨mem,rfl⟩; exact ⟨[p],rfl,mem⟩

private theorem escape_char (ok : simple p) : lexical c .CharacterEscapeSequence (p::src) rest ↔
    ¬Line p ∧ src = rest := by
  have single := singleton_table (c := c) (p := p) (src := src) (rest := rest)
    (nt := .SingleEscapeCharacter) (table := SingleEscapeCharacter) rfl rfl
  have nonsingle := TriviaAudit.exclude (c := c) (src := p::src) (rest := rest)
    (nt := .NonEscapeCharacter)
    (words := SingleEscapeCharacter ++ DecimalDigit ++ [[120],[117]] ++ [[10],[13],[8232],[8233]]) rfl
  rw [TriviaAudit.alternatives (show productions c .CharacterEscapeSequence =
    [⟨[],[.call .SingleEscapeCharacter []],.always⟩,⟨[],[.call .NonEscapeCharacter []],.always⟩] from rfl)]
  apply (or_congr single nonsingle).trans
  rw [line_iff]
  simp [simple] at ok
  have num : [p.val] ∉ DecimalDigit := by simp [DecimalDigit];omega
  by_cases one : [p.val] ∈ SingleEscapeCharacter
  · have good : p.val ∉ [10,13,8232,8233] := by
      simp [SingleEscapeCharacter] at one
      simp;omega
    simp only [List.cons.injEq,and_assoc,exists_eq_left',List.mem_append,one,true_or,
      not_true_eq_false,and_false,or_false,good,not_false_eq_true,true_and]
  · simp only [List.cons.injEq,and_assoc,exists_eq_left',List.mem_append,one,num,or_false,false_or,
      false_and]
    simp [ok.2,ok.1.2,and_comm]

theorem short (quote : Quote q) (ok : simple p) (notPair : ¬(p = 13 ∧ src.head? = some 10)) :
    lexical c (charNT q) (92::p::src) rest ↔ src = rest := by
  rw [escaped quote,escaped_one ok,escape_char ok,TriviaAudit.sequence]
  constructor
  · rintro (⟨_,eq⟩|⟨_,eq,_⟩|eq)
    · exact eq
    · exact (List.cons.inj eq).2
    · cases eq; exact (notPair ⟨rfl,rfl⟩).elim
  · rintro rfl
    by_cases line : Line p
    · exact .inr (.inl ⟨_,rfl,line,fun h e => notPair ⟨h,e⟩⟩)
    · exact .inl ⟨line,rfl⟩

theorem crlf (quote : Quote q) :
    lexical c (charNT q) (92::13::10::src) rest ↔ src = rest := by
  rw [escaped quote,escaped_one (by decide),escape_char (by decide),TriviaAudit.sequence]
  constructor
  · rintro (⟨no,_⟩|⟨_,eq,_,no⟩|eq)
    · exact (no (by decide)).elim
    · cases eq; exact (no rfl rfl).elim
    · cases eq; rfl
  · rintro rfl; exact .inr (.inr rfl)

end Ecma262.Grammar.TokenAudit.FastString
