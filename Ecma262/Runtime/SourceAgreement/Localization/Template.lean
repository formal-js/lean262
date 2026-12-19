module

public import Ecma262.Runtime.SourceAgreement.Localization.Exclusion

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Quoted
open Grammar Lexical Numerals

private def classify (source : List Nat) : Option (List Nat × List Node) :=
  match source with
  | [] => none
  | d :: _ =>
    if d = 92 then
      if followsLine source then some (continuedTree source) else none
    else if line d then
      let p := lineTree source
      some (p.1,[make .LineTerminatorSequence clear p.1 p.2])
    else if d = 36 then some ([36],[literal [36]])
    else some ([d],[unit .SourceCharacter d])

private def slashed (c : Config) (ds s : List Nat) (xs : List Node) :=
  ∃ a sub, ds = 92 :: a ∧
    ((xs = [literal [92],make .TemplateEscapeSequence clear a sub] ∧
      Hit c .TemplateEscapeSequence a s sub) ∨
     (xs = [literal [92],make .NotEscapeSequence clear a sub] ∧
      Hit c .NotEscapeSequence a s sub))

private def Form (c : Config) (ds s : List Nat) (xs : List Node) :=
  ds ≠ [] ∧ match classify (ds ++ s) with
  | some pair => pair = (ds,xs)
  | none => slashed c ds s xs

private theorem form (h : Hit c .TemplateCharacter ds s xs) : Form c ds s xs := by
  obtain ⟨r,m,check,b⟩ := h.row
  change r ∈ rulesTemplateCharacter at m
  simp only [rulesTemplateCharacter,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨rfl,rfl,_⟩ := t.finalLook
    exact ⟨List.cons_ne_nil _ _,rfl⟩
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨_,rfl,p⟩ := t.only
    obtain ⟨_,_,rfl,notLine⟩ := escapeFirst true p
    rw [List.singleton_append]
    refine ⟨List.cons_ne_nil _ _,?_⟩
    simp only [List.cons_append,classify,ite_true,followsLine,notLine,Bool.false_eq_true,ite_false]
    exact ⟨_,_,rfl,.inl ⟨rfl,p⟩⟩
  · obtain ⟨_,_,rfl,rfl,t⟩ := b.chars
    obtain ⟨_,rfl,p⟩ := t.only
    obtain ⟨_,_,rfl,notLine⟩ := (malformed p).notLine
    rw [List.singleton_append]
    refine ⟨List.cons_ne_nil _ _,?_⟩
    simp only [List.cons_append,classify,ite_true,followsLine,notLine,Bool.false_eq_true,ite_false]
    exact ⟨_,_,rfl,.inr ⟨rfl,p⟩⟩
  · obtain ⟨⟨_,rfl⟩,l,k⟩ := continuation b
    refine ⟨List.cons_ne_nil _ _,?_⟩
    simp only [List.cons_append,classify,ite_true] at *
    rw [l];exact k
  · obtain ⟨_,rfl,p⟩ := b.only
    obtain ⟨⟨d,_,rfl,l⟩,k⟩ := lineShape p
    have ne : d ≠ 92 := by rintro rfl;contradiction
    refine ⟨List.cons_ne_nil _ _,?_⟩
    simp only [List.cons_append,classify,ne,l,ite_false,ite_true] at *
    rw [k]
  · obtain ⟨_,rfl,p⟩ := b.only
    obtain ⟨d,rfl,rfl⟩ := p.source
    have ne : d ≠ 92 ∧ d ≠ 36 ∧ line d = false := by
      simp [Condition.holds] at check
      simp [line];omega
    refine ⟨List.cons_ne_nil _ _,?_⟩
    simp [classify,ne,unit]

theorem templatePositive (c : Config) : Positive c .TemplateCharacter := fun h => (form h).1

theorem templatePredict (c : Config) : Predict c .TemplateCharacter := by
  intro ds es r s xs ys x y eq
  have l := (form x).2
  have k := (form y).2
  rw [eq] at l
  cases step : classify (es ++ s) <;> rw [step] at l k
  · obtain ⟨a,u,rfl,h⟩ := l
    obtain ⟨b,v,rfl,j⟩ := k
    have same : a ++ r = b ++ s := (List.cons.inj eq).2
    rcases h with ⟨rfl,p⟩|⟨rfl,p⟩ <;> rcases j with ⟨rfl,q⟩|⟨rfl,q⟩
    · obtain ⟨rfl,rfl⟩ := escapePredict c true p q same
      exact ⟨rfl,rfl⟩
    · exact (excluded p q same).elim
    · exact (excluded q p same.symm).elim
    · obtain ⟨rfl,rfl⟩ := badPredict c p q same
      exact ⟨rfl,rfl⟩
  · exact Prod.mk.inj (Eq.trans (Eq.symm l) k)

theorem noSubstitution (c : Config) : Fixed c .NoSubstitutionTemplate :=
  oneDelimiter (before := 96) (after := [96]) (name := .TemplateCharacters)
    (elem := .TemplateCharacter) rfl rfl (templatePositive c) (templatePredict c)

theorem templateHead (c : Config) : Fixed c .TemplateHead :=
  oneDelimiter (before := 96) (after := [36,123]) (name := .TemplateCharacters)
    (elem := .TemplateCharacter) rfl rfl (templatePositive c) (templatePredict c)

theorem templateMiddle (c : Config) : Fixed c .TemplateMiddle :=
  oneDelimiter (before := 125) (after := [36,123]) (name := .TemplateCharacters)
    (elem := .TemplateCharacter) rfl rfl (templatePositive c) (templatePredict c)

theorem templateTail (c : Config) : Fixed c .TemplateTail :=
  oneDelimiter (before := 125) (after := [96]) (name := .TemplateCharacters)
    (elem := .TemplateCharacter) rfl rfl (templatePositive c) (templatePredict c)

end Ecma262.Runtime.SourceAgreement.Localization.Quoted
