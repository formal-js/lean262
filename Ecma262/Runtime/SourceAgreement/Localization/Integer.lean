module

public import Ecma262.Runtime.SourceAgreement.Localization.Legacy

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Numerals
open Grammar Lexical
open Grammar.StringNumeric (Base)

def Dig (d : Nat) := 48 ≤ d ∧ d ≤ 57
def decCode (d : Nat) := Dig d ∨ d = 95
def letters (ds : List Nat) := ∀ d ∈ ds, decCode d

theorem Digits.decLetters (h : Digits .dec ds xs) : letters ds := by
  intro d mem
  exact (h.symbols d mem).imp decimal_mem id

theorem Digits.first (h : Digits .dec ds xs) :
    ∃ d tail, ds = d :: tail ∧ Dig d := by
  obtain ⟨p,ok,tail,rfl⟩ := h.leading
  exact ⟨p,tail,rfl,decimal_mem ok⟩

def decimals (ds : List Nat) :=
  if ds = [] then [] else [make .DecimalDigits sep ds (tree .dec ds.reverse)]

def continued (ds : List Nat) :=
  if ds.head? = some 95 then separator :: decimals ds.tail else decimals ds

theorem Digits.nodes (h : Digits .dec ds xs) :
    decimals ds = [make .DecimalDigits sep ds xs] := by
  rw [decimals,ite_eq_right h.ne,h.shape]

theorem Digits.more (h : Digits .dec ds xs) :
    continued ds = [make .DecimalDigits sep ds xs] := by
  obtain ⟨p,ok,tail,rfl⟩ := h.leading
  simp [continued,not_separator .dec ok,h.nodes]

theorem Digits.moreSep (h : Digits .dec ds xs) :
    continued (95 :: ds) = [separator,make .DecimalDigits sep ds xs] := by simp [continued,h.nodes]

theorem nonzero {d : Nat} (h : d ∈ [49,50,51,52,53,54,55,56,57]) :
    Dig d ∧ d ≠ 48 := by simp at h;unfold Dig;omega

private def wholeTree : List Nat → List Node
  | [] => []
  | [d] => [unit .DecimalDigit d]
  | 48 :: ds => [make .NonOctalDecimalIntegerLiteral clear (48 :: ds) (nonOctTree (48 :: ds).reverse)]
  | d :: ds => unit .NonZeroDigit d :: continued ds

structure Whole (ds : List Nat) (xs : List Node) : Prop where
  leading : ∃ d tail, ds = d :: tail ∧ Dig d
  symbols : letters ds
  legacy : ∀ tail, ds = 48 :: tail → Oct ds → tail = []
  shape : xs = wholeTree ds

theorem Whole.ne (h : Whole ds xs) : ds ≠ [] := by
  obtain ⟨_,_,rfl,_⟩ := h.leading
  exact List.cons_ne_nil _ _

private theorem multi (d : Nat) (nz : Dig d ∧ d ≠ 48) (ne : ds ≠ []) (valid : letters ds) :
    Whole (d :: ds) (unit .NonZeroDigit d :: continued ds) := by
  refine ⟨⟨_,_,rfl,nz.1⟩,?_,?_,?_⟩
  · intro p m
    rcases List.mem_cons.mp m with rfl|mem
    · exact .inl nz.1
    · exact valid p mem
  · intro _ eq _
    exact (nz.2 (List.cons.inj eq).1).elim
  · rw [wholeTree]
    all_goals simp [ne,nz.2]

theorem whole (h : Read c .DecimalIntegerLiteral clear ds xs) : Whole ds xs := by
  obtain ⟨r,m,b⟩ := h.row
  change r ∈ rulesDecimalIntegerLiteral at m
  simp only [rulesDecimalIntegerLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · obtain ⟨d,mem,rfl,rfl⟩ := b.last (digitTable .dec c)
    have dig : Dig d := decimal_mem mem
    exact ⟨⟨d,[],rfl,dig⟩,by simpa [letters,decCode] using (Or.inl dig : Dig d ∨ d = 95),
      fun _ eq _ => (List.cons.inj eq).2.symm,rfl⟩
  · obtain ⟨d,mem,_,_,rfl,rfl,rest⟩ := b.glyph (nonZeroTable c)
    rcases rest.opt with absent|present
    · obtain ⟨_,rfl,t⟩ := absent.only (enabled ..)
      have sub := digits .dec t
      rw [←sub.more]
      exact multi d (nonzero mem) sub.ne sub.decLetters
    · obtain ⟨a,_,rfl,rfl,last⟩ := present.single (show Glyph c .NumericLiteralSeparator [95] from rfl)
      obtain ⟨_,rfl,t⟩ := last.only (enabled ..)
      have sub := digits .dec t
      have chars : letters (95 :: a) := by
        intro p m
        rcases List.mem_cons.mp m with rfl|m
        · exact .inr rfl
        · exact sub.decLetters p m
      exact sub.moreSep ▸ multi d (nonzero mem) (List.cons_ne_nil _ _) chars
  · obtain ⟨_,rfl,t⟩ := b.only (noArgs ..)
    have sub := nonOctal t
    obtain ⟨tail,rfl⟩ := sub.leading
    refine ⟨⟨48,tail,rfl,by unfold Dig;decide⟩,fun _ m => .inl (sub.digits _ m),fun _ _ oct =>
      (sub.nonOct oct).elim,?_⟩
    have ne : tail ≠ [] := by
      intro eq
      subst tail
      exact sub.nonOct (by simp [Oct])
    rw [sub.shape,wholeTree]
    all_goals simp [ne]


private def bigTree : List Nat → List Node
  | [] => []
  | d :: ds =>
    if d = 48 then [literal [48],suffix] else unit .NonZeroDigit d :: (continued ds ++ [suffix])

structure Big (ds : List Nat) (xs : List Node) : Prop where
  leading : ∃ d tail, ds = d :: tail ∧ Dig d
  symbols : letters ds
  shape : xs = bigTree ds

private theorem bigNonzero (d : Nat) (nz : Dig d ∧ d ≠ 48) (valid : letters ds) :
    Big (d :: ds) (unit .NonZeroDigit d :: (continued ds ++ [suffix])) := by
  refine ⟨⟨_,_,rfl,nz.1⟩,?_,by simp [bigTree,nz.2]⟩
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact .inl nz.1
  exact valid x m

theorem big (h : Read c .DecimalBigIntegerLiteral clear ds xs) :
    ∃ a, ds = a ++ [110] ∧ Big a xs := by
  obtain ⟨r,m,b⟩ := h.row
  change r ∈ rulesDecimalBigIntegerLiteral at m
  simp only [rulesDecimalBigIntegerLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · obtain ⟨_,_,rfl,rfl,last⟩ := b.chars
    obtain ⟨rfl,rfl⟩ := last.endN
    exact ⟨[48],rfl,⟨48,[],rfl,by unfold Dig;decide⟩,by simp [letters,decCode,Dig],rfl⟩
  · obtain ⟨d,mem,_,_,rfl,rfl,rest⟩ := b.glyph (nonZeroTable c)
    rcases rest.opt with absent|present
    · obtain ⟨rfl,rfl⟩ := absent.endN
      exact ⟨[d],rfl,bigNonzero d (nonzero mem) (ds := []) (by simp [letters])⟩
    · obtain ⟨a,_,_,_,rfl,rfl,t,last⟩ := present.call (enabled ..)
      obtain ⟨rfl,rfl⟩ := last.endN
      have sub := digits .dec t
      refine ⟨d :: a,rfl,?_⟩
      simpa only [sub.more,List.singleton_append] using bigNonzero d (nonzero mem) sub.decLetters
  · obtain ⟨d,mem,_,_,rfl,rfl,rest⟩ := b.glyph (nonZeroTable c)
    obtain ⟨_,_,rfl,rfl,more⟩ := rest.single (show Glyph c .NumericLiteralSeparator [95] from rfl)
    obtain ⟨a,_,_,_,rfl,rfl,t,last⟩ := more.call (enabled ..)
    obtain ⟨rfl,rfl⟩ := last.endN
    have sub := digits .dec t
    have valid : letters (95 :: a) := by
      intro p m
      rcases List.mem_cons.mp m with rfl|k
      · exact .inr rfl
      · exact sub.decLetters p k
    refine ⟨d :: 95 :: a,rfl,?_⟩
    simpa only [sub.moreSep,List.cons_append,List.nil_append,separator] using
      bigNonzero d (nonzero mem) valid

end Ecma262.Runtime.SourceAgreement.Localization.Numerals
