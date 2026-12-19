module

public import Ecma262.Runtime.SourceAgreement.Localization.Suffix

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Quoted
open Grammar Lexical Numerals
open Grammar.StringNumeric (Base)

theorem Hit.ofCode (code : Code c nt) : Predict c nt := by
  intro _ _ _ _ _ _ p q eq
  obtain ⟨a,b,rfl,rfl,l⟩ := p
  obtain ⟨u,v,rfl,rfl,r⟩ := q
  have same : input a ++ input b = input u ++ input v := by
    rw [← Numerals.spelling a,← Numerals.spelling b,← Numerals.spelling u,
      ← Numerals.spelling v,← StringNumeric.tokens_append,← StringNumeric.tokens_append,eq]
  obtain ⟨sp,cs⟩ := code ⟨_,l⟩ ⟨_,r⟩ same
  rw [←Notation.spelling_input,←Notation.spelling_input,sp,cs]
  exact ⟨rfl,rfl⟩

theorem Predict.fixed (p : Predict c nt) : Fixed c nt := fun a b => (p a b rfl).2

theorem Hit.source (h : Hit c .SourceCharacter ds rest xs) :
    ∃ d, ds = [d] ∧ xs = [literal [d]] := by
  obtain ⟨a,b,rfl,rfl,l⟩ := h
  obtain ⟨p,k,rfl⟩ := sourceCharacter (show Piece c .SourceCharacter _ _ from ⟨_,l⟩)
  have eq : a = [p] := (List.map_inj_right (fun _ _ h => (List.cons.inj (Token.mk.inj h).1).1)).mp k
  subst a
  exact ⟨p.val,rfl,by rw [literal,show [p.val] = [p].map Fin.val by rfl,Numerals.spelling]⟩

def line (d : Nat) : Bool := [[10],[13],[8232],[8233]].contains [d]

/-- The second code point after CR disambiguates the two CR rules.
Other line terminators are always single code points. -/
def lineTree : List Nat → List Nat × List Node
  | 13 :: 10 :: _ => ([13,10],[literal [13],literal [10]])
  | d :: _ => ([d],[literal [d]])
  | [] => ([],[])

theorem lineShape (h : Hit c .LineTerminatorSequence ds rest xs) :
    (∃ d tail, ds = d :: tail ∧ line d = true) ∧ lineTree (ds ++ rest) = (ds,xs) := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesLineTerminatorSequence at m
  simp only [rulesLineTerminatorSequence,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨rfl,rfl⟩ := d.raw.bare
    exact ⟨⟨_,_,rfl,rfl⟩,rfl⟩
  · obtain ⟨_,_,rfl,rfl,t⟩ := d.chars
    obtain ⟨rfl,rfl,ok⟩ := t.finalLook
    refine ⟨⟨_,_,rfl,rfl⟩,?_⟩
    cases rest with
    | nil => rfl
    | cons x ds =>
      have ne : x ≠ 10 := by rintro rfl;contradiction
      simp [lineTree,ne]
  · obtain ⟨rfl,rfl⟩ := d.raw.bare
    exact ⟨⟨_,_,rfl,rfl⟩,rfl⟩
  · obtain ⟨rfl,rfl⟩ := d.raw.bare
    exact ⟨⟨_,_,rfl,rfl⟩,rfl⟩
  · obtain ⟨_,_,rfl,rfl,t⟩ := d.chars
    obtain ⟨rfl,rfl⟩ := t.raw.bare
    exact ⟨⟨_,_,rfl,rfl⟩,rfl⟩

theorem continued (h : Hit c .LineContinuation ds rest xs) :
    ∃ d tail sub, ds = 92 :: d :: tail ∧
      xs = [literal [92],make .LineTerminatorSequence clear (d :: tail) sub] ∧
      line d = true ∧ lineTree ((d :: tail) ++ rest) = (d :: tail,sub) := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesLineContinuation at m
  cases List.mem_singleton.mp m
  obtain ⟨_,_,rfl,rfl,t⟩ := d.chars
  obtain ⟨_,rfl,last⟩ := t.only
  obtain ⟨⟨_,_,rfl,ok⟩,eq⟩ := lineShape last
  exact ⟨_,_,_,rfl,rfl,ok,eq⟩

def special (d : Nat) : Bool :=
  (DecimalDigit ++ [[120],[117]] ++ [[10],[13],[8232],[8233]]).contains [d]

def directTree (d : Nat) : List Node :=
  if SingleEscapeCharacter.contains [d] then [unit .SingleEscapeCharacter d]
  else [make .NonEscapeCharacter clear [d] [unit .SourceCharacter d]]

private def values := [39,34,92,98,102,110,114,116,118]

theorem character (h : Hit c .CharacterEscapeSequence ds rest xs) :
    ∃ d, ds = [d] ∧ special d = false ∧ xs = directTree d := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesCharacterEscapeSequence at m
  rcases List.mem_cons.mp m with rfl|n
  · obtain ⟨p,mem,rfl,rfl⟩ := d.raw.last (show Glyph c .SingleEscapeCharacter values from rfl)
    simp only [values,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl,rfl,rfl⟩
  · cases List.mem_singleton.mp n
    obtain ⟨_,rfl,last⟩ := d.only
    obtain ⟨row,m,check,b⟩ := last.row
    change row ∈ rulesNonEscapeCharacter at m
    cases List.mem_singleton.mp m
    obtain ⟨_,rfl,f⟩ := b.only
    obtain ⟨p,rfl,rfl⟩ := f.source
    have exclude : (SingleEscapeCharacter ++ DecimalDigit ++ [[120],[117]] ++
        [[10],[13],[8232],[8233]]).contains [p] = false := by
      change (!(_ : List (List Nat)).contains [p]) = true at check
      simpa using check
    simp only [List.contains_append,Bool.or_eq_false_iff] at exclude
    refine ⟨p,rfl,?_,?_⟩
    · simp only [special,List.contains_append,Bool.or_eq_false_iff]
      exact ⟨⟨exclude.1.1.2,exclude.1.2⟩,exclude.2⟩
    · rw [directTree,exclude.1.1.1];rfl

theorem hexEscape (h : Hit c .HexEscapeSequence ds rest xs) :
    ∃ x ∈ Base.hex.codes, ∃ y ∈ Base.hex.codes, ds = [120,x,y] ∧
      xs = [literal [120],unit .HexDigit x,unit .HexDigit y] := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesHexEscapeSequence at m
  cases List.mem_singleton.mp m
  obtain ⟨_,_,rfl,rfl,more⟩ := d.chars
  obtain ⟨x,m,_,_,rfl,rfl,t⟩ := more.glyph (digitTable .hex c)
  obtain ⟨y,n,rfl,rfl⟩ := t.raw.last (digitTable .hex c)
  exact ⟨x,m,y,n,rfl,rfl⟩

end Ecma262.Runtime.SourceAgreement.Localization.Quoted
