module

public import Ecma262.Runtime.SourceAgreement.Localization.OctalEscape

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Quoted
open Grammar Lexical Numerals
open Grammar.StringNumeric (Base)

def escapeName (templ : Bool) : NT := if templ then .TemplateEscapeSequence else .EscapeSequence

private def kind : List Nat → Option NT
  | [] => none
  | d :: rest =>
    if d = 48 ∧ nextIs DecimalDigit rest = false then none
    else if 48 ≤ d ∧ d ≤ 55 then some .LegacyOctalEscapeSequence
    else if d = 56 ∨ d = 57 then some .NonOctalDecimalEscapeSequence
    else if d = 120 then some .HexEscapeSequence
    else if d = 117 then some .UnicodeEscapeSequence
    else some .CharacterEscapeSequence

theorem unicodeStart (h : Hit c .UnicodeEscapeSequence ds rest xs) :
    ∃ tail, ds = 117 :: tail := by
  obtain ⟨r,m,_,d⟩ := h.row
  change r ∈ rulesUnicodeEscapeSequence at m
  rcases List.mem_cons.mp m with rfl|k
  · obtain ⟨_,_,rfl,_⟩ := d.chars;exact ⟨_,rfl⟩
  cases List.mem_singleton.mp k
  obtain ⟨_,_,rfl,_⟩ := d.chars;exact ⟨_,rfl⟩

theorem ordinaryPredict (c : Config) : Predict c .CharacterEscapeSequence := by
  intro _ _ _ _ _ _ p q eq
  obtain ⟨_,rfl,_,rfl⟩ := character p
  obtain ⟨_,rfl,_,rfl⟩ := character q
  cases (List.cons.inj eq).1
  exact ⟨rfl,rfl⟩

theorem nonOctPredict (c : Config) : Predict c .NonOctalDecimalEscapeSequence := by
  intro _ _ _ _ _ _ p q eq
  have table : Glyph c .NonOctalDecimalEscapeSequence [56,57] := rfl
  obtain ⟨_,_,rfl,rfl⟩ := glyph table p.read
  obtain ⟨_,_,rfl,rfl⟩ := glyph table q.read
  cases (List.cons.inj eq).1
  exact ⟨rfl,rfl⟩

theorem hexPredict (c : Config) : Predict c .HexEscapeSequence := by
  intro _ _ _ _ _ _ p q eq
  obtain ⟨_,_,_,_,rfl,rfl⟩ := hexEscape p
  obtain ⟨_,_,_,_,rfl,rfl⟩ := hexEscape q
  simp only [List.cons_append,List.cons.injEq] at eq
  obtain ⟨_,rfl,rfl,_⟩ := eq
  exact ⟨rfl,rfl⟩

theorem specialExcludes (h : special d = false) : line d = false ∧
    (d < 48 ∨ 57 < d) ∧ d ≠ 120 ∧ d ≠ 117 := by
  simp only [special,List.contains_append,Bool.or_eq_false_iff] at h
  refine ⟨h.2,?_⟩
  obtain ⟨a,b⟩ := h.1
  simp [DecimalDigit] at a b
  omega

private def via (c : Config) (ds rest : List Nat) (xs : List Node) : Option NT → Prop
  | none => ds = [48] ∧ xs = [literal [48]]
  | some nt => Predict c nt ∧ ∃ sub, xs = [make nt clear ds sub] ∧ Hit c nt ds rest sub

private def classified (c : Config) (ds rest : List Nat) (xs : List Node) :=
  (∃ d tail, ds = d :: tail ∧ line d = false) ∧ via c ds rest xs (kind (ds ++ rest))

private theorem ordinary (b : Match c [.call .CharacterEscapeSequence []] ds rest xs) :
    classified c ds rest xs := by
  obtain ⟨sub,rfl,h⟩ := b.only
  obtain ⟨d,rfl,other,_⟩ := character h
  obtain ⟨l,dec,x,u⟩ := specialExcludes other
  refine ⟨⟨_,_,rfl,l⟩,?_⟩
  have key : kind ([d] ++ rest) = some .CharacterEscapeSequence := by
    simp [kind,show d ≠ 48 by omega,show ¬(48 ≤ d ∧ d ≤ 55) by omega,
      show d ≠ 56 by omega,show d ≠ 57 by omega,x,u]
  rw [key]
  exact ⟨ordinaryPredict c,_,rfl,h⟩

private theorem zero (b : Match c [.chars [48],.look false [[.word DecimalDigit]]] ds rest xs) :
    classified c ds rest xs := by
  obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
  obtain ⟨rfl,rfl,look⟩ := t.finalLook
  exact ⟨⟨_,_,rfl,rfl⟩,by simp [kind,look,via]⟩

private theorem legacy (b : Match c [.call .LegacyOctalEscapeSequence []] ds rest xs) :
    classified c ds rest xs := by
  obtain ⟨sub,rfl,h⟩ := b.only
  obtain ⟨d,tail,rfl,lo,hi,z⟩ := legacyFirst h
  refine ⟨⟨_,_,rfl,by simp [line];omega⟩,?_⟩
  have key : kind (d :: (tail ++ rest)) = some .LegacyOctalEscapeSequence := by
    have ne : ¬ (d = 48 ∧ nextIs DecimalDigit (tail ++ rest) = false) :=
      fun e => Bool.noConfusion ((z e.1).symm.trans e.2)
    rw [kind,ite_eq_right ne,ite_eq_left ⟨lo,hi⟩]
  rw [List.cons_append,key]
  exact ⟨legacyPredict c,_,rfl,h⟩

private theorem high (b : Match c [.call .NonOctalDecimalEscapeSequence []] ds rest xs) :
    classified c ds rest xs := by
  obtain ⟨sub,rfl,h⟩ := b.only
  obtain ⟨d,m,rfl,_⟩ := glyph (show Glyph c .NonOctalDecimalEscapeSequence [56,57] from rfl) h.read
  simp at m
  rcases m with rfl|rfl <;> exact ⟨⟨_,_,rfl,rfl⟩,nonOctPredict c,_,rfl,h⟩

private theorem hex (b : Match c [.call .HexEscapeSequence []] ds rest xs) :
    classified c ds rest xs := by
  obtain ⟨sub,rfl,h⟩ := b.only
  obtain ⟨_,_,_,_,rfl,_⟩ := hexEscape h
  exact ⟨⟨_,_,rfl,rfl⟩,hexPredict c,_,rfl,h⟩

private theorem unicode (b : Match c [.call .UnicodeEscapeSequence []] ds rest xs) :
    classified c ds rest xs := by
  obtain ⟨sub,rfl,h⟩ := b.only
  obtain ⟨_,rfl⟩ := unicodeStart h
  exact ⟨⟨_,_,rfl,rfl⟩,Hit.ofCode (escape c),_,rfl,h⟩

private theorem classify (templ : Bool) (h : Hit c (escapeName templ) ds rest xs) :
    classified c ds rest xs := by
  obtain ⟨r,m,_,d⟩ := h.row
  cases templ
  · change r ∈ rulesEscapeSequence at m
    simp only [rulesEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ordinary d
    · exact zero d
    · exact legacy d
    · exact high d
    · exact hex d
    · exact unicode d
  · change r ∈ rulesTemplateEscapeSequence at m
    simp only [rulesTemplateEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ordinary d
    · exact zero d
    · exact hex d
    · exact unicode d

theorem escapeFirst (templ : Bool) (h : Hit c (escapeName templ) ds rest xs) :
    ∃ d tail, ds = d :: tail ∧ line d = false := (classify templ h).1

theorem escapePredict (c : Config) (templ : Bool) : Predict c (escapeName templ) := by
  intro ds es r s xs ys p q eq
  have left := (classify templ p).2
  have right := (classify templ q).2
  rw [eq] at left
  cases h : kind (es ++ s) <;> rw [h,via] at left right
  · exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩
  · obtain ⟨det,_,rfl,a⟩ := left
    obtain ⟨_,_,rfl,b⟩ := right
    obtain ⟨rfl,rfl⟩ := det a b eq
    exact ⟨rfl,rfl⟩

end Ecma262.Runtime.SourceAgreement.Localization.Quoted
