module

public import Ecma262.Runtime.SourceAgreement.Localization.TextCode

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Quoted
open Grammar Lexical Numerals
open Grammar.StringNumeric (Base)

private def legacyTree : List Nat → List Nat × List Node
  | [] => ([],[])
  | d :: rest =>
    if nextIs OctalDigit rest then
      let b := rest.headD 0
      if 52 ≤ d then ([d,b],[unit .FourToSeven d,unit .OctalDigit b])
      else
        if nextIs OctalDigit rest.tail then
          let t := rest.tail.headD 0
          ([d,b,t],[unit .ZeroToThree d,unit .OctalDigit b,unit .OctalDigit t])
        else ([d,b],[unit .ZeroToThree d,unit .OctalDigit b])
    else
      if d = 48 then ([d],[literal [d]])
      else ([d],[make .NonZeroOctalDigit clear [d] [unit .OctalDigit d]])

private theorem starts (m : d ∈ Base.octal.codes) (rest : List Nat) :
    nextIs OctalDigit (d :: rest) = true := by
  simp [Base.codes] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem hasHex (m : d ∈ Base.hex.codes) (rest : List Nat) :
    nextIs HexDigit (d :: rest) = true := by
  change HexDigit.contains [d] = true
  apply List.contains_iff_mem.mpr
  exact (show [d] ∈ Base.hex.codes.map (fun n => [n]) from List.mem_map.mpr ⟨_,m,rfl⟩)

theorem hasDecimal (m : d ∈ Base.dec.codes) (rest : List Nat) :
    nextIs DecimalDigit (d :: rest) = true := by
  change DecimalDigit.contains [d] = true
  apply List.contains_iff_mem.mpr
  exact (show [d] ∈ Base.dec.codes.map (fun n => [n]) from List.mem_map.mpr ⟨_,m,rfl⟩)

private theorem nonzeroOct (h : Hit c .NonZeroOctalDigit ds rest xs) :
    ∃ d, ds = [d] ∧ xs = [unit .OctalDigit d] ∧ 49 ≤ d ∧ d ≤ 55 := by
  obtain ⟨r,m,check,b⟩ := h.row
  change r ∈ rulesNonZeroOctalDigit at m
  cases List.mem_singleton.mp m
  obtain ⟨d,mem,rfl,rfl⟩ := b.raw.last (digitTable .octal c)
  have ne : d ≠ 48 := by rintro rfl;contradiction
  have := octal_mem mem
  exact ⟨d,rfl,rfl,by omega,by omega⟩

private theorem zeroNext
    (h : Match c [.look true [[.word [[56]]],[.word [[57]]]]] ds rest xs) :
    ds = [] ∧ xs = [] ∧ nextIs OctalDigit rest = false ∧ nextIs DecimalDigit rest = true := by
  obtain ⟨rfl,rfl⟩ := (show ds = [] ∧ xs = [] from by
    obtain ⟨a,b,rfl,rfl,d,rfl⟩ := h
    cases d with
    | look eq next => exact (Match.raw (show Match c [] _ _ _ from ⟨a,b,rfl,rfl,next,rfl⟩)).done)
  obtain ⟨a,b,t,rfl,d,_⟩ := h
  simp at t
  subst a
  cases d with
  | look eq _ =>
    cases b with
    | nil => contradiction
    | cons p ps =>
      simp [input,ahead] at eq
      rcases eq with h|h <;> simp [nextIs,h,OctalDigit,DecimalDigit]

private theorem legacy (h : Hit c .LegacyOctalEscapeSequence ds rest xs) :
    (∃ d tail, ds = d :: tail ∧ 48 ≤ d ∧ d ≤ 55 ∧
       (d = 48 → nextIs DecimalDigit (tail ++ rest) = true)) ∧
    legacyTree (ds ++ rest) = (ds,xs) := by
  obtain ⟨r,m,_,b⟩ := h.row
  change r ∈ rulesLegacyOctalEscapeSequence at m
  simp only [rulesLegacyOctalEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,_,rfl,rfl,k⟩ := b.chars
    obtain ⟨rfl,rfl,notOct,dec⟩ := zeroNext k
    exact ⟨⟨48,[],rfl,by decide,by decide,fun _ => dec⟩,by simp [legacyTree,notOct]⟩
  · obtain ⟨_,_,_,_,rfl,rfl,k,t⟩ := b.call
    obtain ⟨rfl,rfl,last⟩ := t.finalLook
    obtain ⟨d,rfl,rfl,lo,hi⟩ := nonzeroOct k
    refine ⟨⟨d,[],rfl,by omega,hi,by intro;omega⟩,?_⟩
    simp [legacyTree,last,show d ≠ 48 by omega]
  · obtain ⟨a,m,_,_,rfl,rfl,k⟩ := b.glyph (show Glyph c .ZeroToThree [48,49,50,51] from rfl)
    obtain ⟨d,mem,_,_,rfl,rfl,t⟩ := k.glyph (digitTable .octal c)
    obtain ⟨rfl,rfl,last⟩ := t.finalLook
    simp at m
    refine ⟨⟨a,[d],rfl,by omega,by omega,fun _ => hasDecimal (by
      simp [Base.codes] at mem ⊢;omega) rest⟩,?_⟩
    simp [legacyTree,starts mem,last,show ¬52 ≤ a by omega,Base.digit]
  · obtain ⟨a,m,_,_,rfl,rfl,k⟩ := b.glyph (show Glyph c .FourToSeven [52,53,54,55] from rfl)
    obtain ⟨d,mem,rfl,rfl⟩ := k.raw.last (digitTable .octal c)
    simp at m
    refine ⟨⟨a,[d],rfl,by omega,by omega,by intro;omega⟩,?_⟩
    simp [legacyTree,starts mem,show 52 ≤ a by omega,Base.digit]
  · obtain ⟨a,m,_,_,rfl,rfl,k⟩ := b.glyph (show Glyph c .ZeroToThree [48,49,50,51] from rfl)
    obtain ⟨d,mem,_,_,rfl,rfl,t⟩ := k.glyph (digitTable .octal c)
    obtain ⟨e,n,rfl,rfl⟩ := t.raw.last (digitTable .octal c)
    simp at m
    refine ⟨⟨a,[d,e],rfl,by omega,by omega,fun _ => hasDecimal (by
      simp [Base.codes] at mem ⊢;omega) (e :: rest)⟩,?_⟩
    simp [legacyTree,starts mem,starts n,show ¬52 ≤ a by omega,Base.digit]

theorem legacyPredict (c : Config) : Predict c .LegacyOctalEscapeSequence := by
  intro _ _ _ _ _ _ p q eq
  exact Prod.mk.inj ((legacy p).2.symm.trans ((congrArg legacyTree eq).trans (legacy q).2))

theorem legacyFirst (h : Hit c .LegacyOctalEscapeSequence ds rest xs) :
    ∃ d tail, ds = d :: tail ∧ 48 ≤ d ∧ d ≤ 55 ∧
      (d = 48 → nextIs DecimalDigit (tail ++ rest) = true) := (legacy h).1

end Ecma262.Runtime.SourceAgreement.Localization.Quoted
