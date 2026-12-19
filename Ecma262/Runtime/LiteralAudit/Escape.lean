module

public import Ecma262.Runtime.LiteralAudit.Digits

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralAudit
open Grammar NumericText StringNumeric
open SourceAgreement.Localization
open SourceAgreement.Localization.Numerals
open SourceAgreement.Localization.Quoted

variable {ds rest : List Nat} {c : Config} {xs : List Node} {nt : NT}

theorem point_bound (h : Hit c nt [d] rest xs) : d < 1114112 := by
  obtain ⟨ps,_,eq,_⟩ := h
  obtain ⟨a,rfl,rfl⟩ := List.map_eq_singleton_iff.mp eq
  exact a.isLt

theorem octal_escape (h : Hit c .LegacyOctalEscapeSequence ds rest xs) :
    (∀ d ∈ ds, d ∈ Base.octal.codes) ∧ ds ≠ [] ∧ numeralValue 8 ds < 256 := by
  have code (d : Nat) : d ∈ Base.octal.codes ↔ 48 ≤ d ∧ d ≤ 55 := by
    simp [Base.codes]
    omega
  obtain ⟨r,m,_,b⟩ := h.row
  change r ∈ rulesLegacyOctalEscapeSequence at m
  simp only [rulesLegacyOctalEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,_,rfl,_,k⟩ := b.chars
    obtain ⟨a,z,rfl,rfl,d,_⟩ := k
    cases d with
    | look _ next =>
      obtain ⟨empty,_⟩ := (Match.raw (show Match c [] _ _ _ from ⟨a,z,rfl,rfl,next,rfl⟩)).done
      rw [empty]
      exact ⟨by simp [code],by decide,by decide⟩
  · obtain ⟨_,_,_,_,rfl,_,k,t⟩ := b.call
    obtain ⟨rfl,_⟩ := t.finalLook
    obtain ⟨row,mem,_,u⟩ := k.row
    change row ∈ rulesNonZeroOctalDigit at mem
    cases List.mem_singleton.mp mem
    obtain ⟨d,md,rfl,_⟩ := u.raw.last (digitTable .octal c)
    have bd := octal_mem md
    exact ⟨by simp [md],by simp,by simp [numeralValue,show d ≤ 57 by omega]; omega⟩
  · obtain ⟨a,m,_,_,rfl,_,k⟩ := b.glyph (show Glyph c .ZeroToThree [48,49,50,51] from rfl)
    obtain ⟨d,mem,_,_,rfl,_,t⟩ := k.glyph (digitTable .octal c)
    obtain ⟨rfl,_⟩ := t.finalLook
    simp at m
    have bd := octal_mem mem
    simp [code,numeralValue,show a ≤ 57 by omega,show d ≤ 57 by omega]
    omega
  · obtain ⟨a,m,_,_,rfl,_,k⟩ := b.glyph (show Glyph c .FourToSeven [52,53,54,55] from rfl)
    obtain ⟨d,mem,rfl,_⟩ := k.raw.last (digitTable .octal c)
    simp at m
    have bd := octal_mem mem
    simp [code,numeralValue,show a ≤ 57 by omega,show d ≤ 57 by omega]
    omega
  · obtain ⟨a,m,_,_,rfl,_,k⟩ := b.glyph (show Glyph c .ZeroToThree [48,49,50,51] from rfl)
    obtain ⟨d,mem,_,_,rfl,_,t⟩ := k.glyph (digitTable .octal c)
    obtain ⟨e,mem',rfl,_⟩ := t.raw.last (digitTable .octal c)
    simp at m
    have bd := octal_mem mem
    have be := octal_mem mem'
    simp [code,numeralValue,show a ≤ 57 by omega,show d ≤ 57 by omega,show e ≤ 57 by omega]
    omega

inductive EscapeMeaning : List Nat → CodePoint → Prop
  | ordinary (special : Quoted.special d = false) (ok : characterEscape d < 1114112) :
      EscapeMeaning [d] ⟨characterEscape d,ok⟩
  | zero : EscapeMeaning [48] 0
  | octal {xs : List Nat} (codes : ∀ d ∈ xs, d ∈ Base.octal.codes) (ne : xs ≠ [])
      (bound : numeralValue 8 xs < 256) :
      EscapeMeaning xs ⟨numeralValue 8 xs,by omega⟩
  | nonOctal (ok : d = 56 ∨ d = 57) : EscapeMeaning [d] ⟨d,by omega⟩
  | hex {xs : List Nat} (codes : HexRun xs) (len : xs.length = 2)
      (bound : numeralValue 16 xs < 256) :
      EscapeMeaning (120::xs) ⟨numeralValue 16 xs,by omega⟩
  | four {xs : List Nat} (codes : HexRun xs) (len : xs.length = 4)
      (bound : numeralValue 16 xs < 65536) :
      EscapeMeaning (117::xs) ⟨numeralValue 16 xs,by omega⟩
  | braced {xs : List Nat} (codes : HexRun xs) (ne : xs ≠ []) (ok : numeralValue 16 xs < 1114112) :
      EscapeMeaning (117::123::(xs ++ [125])) ⟨numeralValue 16 xs,ok⟩

private theorem as_point (bd : n < 1114112) : asPoint n = some ⟨n,bd⟩ := dite_eq_left bd

theorem unicode (h : Hit c .UnicodeEscapeSequence ds rest xs) :
    ∃ p, EscapeMeaning ds p ∧ unicodeEscape ds = some p := by
  obtain ⟨r,m,_,b⟩ := h.row
  change r ∈ rulesUnicodeEscapeSequence at m
  rcases List.mem_cons.mp m with rfl|m
  · obtain ⟨tail,_,rfl,_,next⟩ := b.chars
    obtain ⟨_,_,sub⟩ := next.only
    obtain ⟨valid,len⟩ := fourDigits sub
    have bound := mv_bound .hex valid
    rw [len] at bound
    refine ⟨_,.four valid len bound,?_⟩
    cases tail with
    | nil => contradiction
    | cons d ds =>
      have ne := (Hex.notBrace (valid _ (.head _))).1
      have digit := digits_mv .hex valid (by simp)
      simp only [List.singleton_append,unicodeEscape]
      split
      · rename_i e; cases e; contradiction
      case h_3 => rename_i bad; exact (bad _ rfl).elim
      rename_i eq; cases eq
      change (readDigits Base.hex.radix (d :: ds)).bind asPoint = _
      rw [digit]
      exact as_point (Nat.lt_trans bound (by decide))
  cases List.mem_singleton.mp m
  obtain ⟨_,_,rfl,_,next⟩ := b.chars
  obtain ⟨_,_,_,_,rfl,_,sub,last⟩ := next.call
  obtain ⟨rfl,_⟩ := last.raw.bare
  obtain ⟨ne,valid,_,bound⟩ := pointOK sub
  refine ⟨_,.braced valid ne (Nat.lt_succ_of_le bound),?_⟩
  simp only [List.cons_append,List.nil_append,unicodeEscape,List.dropLast_concat]
  change (readDigits Base.hex.radix _).bind asPoint = _
  rw [digits_mv .hex valid ne]
  exact as_point (Nat.lt_succ_of_le bound)

theorem escape (h : Hit c .EscapeSequence ds rest xs) :
    ∃ p, EscapeMeaning ds p ∧
      escapeSV (make .EscapeSequence Lexical.clear ds xs) = some (UTF16.encode p) := by
  obtain ⟨r,m,_,b⟩ := h.row
  change r ∈ rulesEscapeSequence at m
  simp only [rulesEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨nodes,rfl,k⟩ := b.only
    obtain ⟨d,rfl,ok,_⟩ := Quoted.character k
    have bd : characterEscape d < 1114112 := by
      have := point_bound k
      unfold characterEscape
      split <;> omega
    refine ⟨_,.ordinary ok bd,?_⟩
    have sym : (make .CharacterEscapeSequence Lexical.clear [d] nodes).symbol =
        some .CharacterEscapeSequence := rfl
    have source := text k.read
    generalize make .CharacterEscapeSequence Lexical.clear [d] nodes = child at source sym ⊢
    simp only [escapeSV,make,Node.children,sym,source,as_point bd]
    rfl
  · obtain ⟨_,_,rfl,rfl,last⟩ := b.chars
    obtain ⟨rfl,rfl,_⟩ := last.finalLook
    exact ⟨0,.zero,rfl⟩
  · obtain ⟨_,rfl,k⟩ := b.only
    obtain ⟨digits,ne,bound⟩ := octal_escape k
    refine ⟨_,.octal digits ne bound,?_⟩
    change (do
      let n ← readDigits Base.octal.radix (make _ _ _ _).text
      return UTF16.encode (← asPoint n)) = _
    rw [text k.read,digits_mv .octal digits ne]
    have bd : numeralValue Base.octal.radix.val ds < 1114112 := Nat.lt_trans bound (by decide)
    simp [as_point bd]
    rfl
  · obtain ⟨_,rfl,k⟩ := b.only
    obtain ⟨d,m,rfl,_⟩ := glyph (show Glyph c .NonOctalDecimalEscapeSequence [56,57] from rfl) k.read
    simp at m
    refine ⟨_,.nonOctal m,?_⟩
    rcases m with rfl|rfl <;> rfl
  · obtain ⟨_,rfl,k⟩ := b.only
    obtain ⟨a,ma,d,md,rfl,_⟩ := hexEscape k
    have codes : HexRun [a,d] := by simp [HexRun,Hex,ma,md]
    have bd := mv_bound .hex codes
    refine ⟨_,.hex codes rfl bd,?_⟩
    change (do
      let n ← readDigits Base.hex.radix (make _ _ _ _).text.tail
      return UTF16.encode (← asPoint n)) = _
    rw [text k.read,List.tail_cons,digits_mv .hex codes (by simp)]
    have bound : numeralValue Base.hex.radix.val [a,d] < 1114112 := Nat.lt_trans bd (show 256 < 1114112 by decide)
    simp [as_point bound]
    rfl
  · obtain ⟨_,rfl,k⟩ := b.only
    obtain ⟨p,meaning,value⟩ := unicode k
    refine ⟨_,meaning,?_⟩
    change (do return UTF16.encode (← unicodeEscape (make _ _ _ _).text)) = _
    rw [text k.read,value]
    rfl

end Ecma262.Runtime.LiteralAudit
