module

public import Ecma262.Runtime.SourceAgreement.Localization.CodePoints

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Numerals
open Grammar Lexical
open Grammar.StringNumeric (Base charRule)

def unit (nt : NT) (d : Nat) :=
  make nt clear [d] [literal [d]]

def separator := unit .NumericLiteralSeparator 95
def suffix := unit .BigIntLiteralSuffix 110

def Glyph (c : Config) (nt : NT) (codes : List Nat) :=
  productions c nt = codes.map charRule

theorem glyph (table : Glyph c nt codes) (h : Read c nt clear ds xs) :
    ∃ d ∈ codes, ds = [d] ∧ xs = [literal [d]] := by
  obtain ⟨r,m,body⟩ := h.row
  rw [table] at m
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
  exact ⟨d,md,body.bare⟩

theorem Body.glyph (table : Glyph c nt codes) (h : Body c env (.call nt [] :: body) ds xs) :
    ∃ d ∈ codes, ∃ tail ys, ds = d :: tail ∧ xs = unit nt d :: ys ∧ Body c env body tail ys := by
  obtain ⟨_,_,_,_,rfl,rfl,read,last⟩ := h.call (noArgs ..)
  obtain ⟨d,m,rfl,rfl⟩ := Numerals.glyph table read
  exact ⟨d,m,_,_,rfl,rfl,last⟩

theorem Body.single (table : Glyph c nt [d]) (h : Body c env (.call nt [] :: body) ds xs) :
    ∃ tail ys, ds = d :: tail ∧ xs = unit nt d :: ys ∧ Body c env body tail ys := by
  obtain ⟨_,m,t⟩ := h.glyph table
  cases List.mem_singleton.mp m
  exact t

theorem Body.last (table : Glyph c nt codes) (h : Body c env [.call nt []] ds xs) :
    ∃ d ∈ codes, ds = [d] ∧ xs = [unit nt d] := by
  obtain ⟨d,m,_,_,rfl,rfl,t⟩ := h.glyph table
  obtain ⟨rfl,rfl⟩ := t.done
  exact ⟨d,m,rfl,rfl⟩

theorem Body.endN (h : Body c env [.call .BigIntLiteralSuffix []] ds xs) :
    ds = [110] ∧ xs = [suffix] := by
  obtain ⟨d,m,p⟩ := h.last (table := (show Glyph c .BigIntLiteralSuffix [110] from rfl))
  cases List.mem_singleton.mp m
  exact p

theorem digitTable (b : Base) (c : Config) : Glyph c b.digit b.codes := by cases b <;> rfl

theorem exponentTable (c : Config) : Glyph c .ExponentIndicator [101,69] := by rfl
theorem nonZeroTable (c : Config) : Glyph c .NonZeroDigit [49,50,51,52,53,54,55,56,57] := rfl
theorem nonOctalTable (c : Config) : Glyph c .NonOctalDigit [56,57] := rfl

theorem digitBounds (b : Base) (m : d ∈ b.codes) :
    (48 ≤ d ∧ d ≤ 57) ∨ (65 ≤ d ∧ d ≤ 70) ∨ (97 ≤ d ∧ d ≤ 102) := by
  cases b <;> simp [Base.codes] at m <;> omega

theorem not_separator (b : Base) (m : d ∈ b.codes) : d ≠ 95 := by
  have := digitBounds b m
  omega

def tree (b : Base) : List Nat → List Node
  | [] => []
  | [d] => [unit b.digit d]
  | d :: 95 :: rest =>
    [make b.digits sep rest.reverse (tree b rest),separator,unit b.digit d]
  | d :: rest =>
    [make b.digits sep rest.reverse (tree b rest),unit b.digit d]

theorem tree_step (m : p ∈ b.codes) :
    tree b (d :: p :: ds) = [make b.digits sep (p :: ds).reverse (tree b (p :: ds)),
      unit b.digit d] := by
  have ne := not_separator b m
  rw [tree]
  all_goals simp [ne]

structure Digits (b : Base) (ds : List Nat) (xs : List Node) : Prop where
  leading : ∃ p ∈ b.codes, ∃ tail, ds = p :: tail
  final : ∃ p ∈ b.codes, ∃ prior, ds = prior ++ [p]
  symbols : ∀ d ∈ ds, d ∈ b.codes ∨ d = 95
  shape : xs = tree b ds.reverse

theorem Digits.ne (h : Digits b ds xs) : ds ≠ [] := by
  obtain ⟨_,_,_,rfl⟩ := h.leading
  exact List.cons_ne_nil _ _

theorem Digits.initial (d : Nat) (m : d ∈ b.codes) : Digits b [d] [unit b.digit d] :=
  ⟨⟨d,m,[],rfl⟩,⟨d,m,[],rfl⟩,by simp [m],rfl⟩

theorem Digits.step (h : Digits b ds xs) (m : d ∈ b.codes) :
    Digits b (ds ++ [d]) [make b.digits sep ds xs,unit b.digit d] := by
  refine ⟨?_,⟨d,m,ds,rfl⟩,?_,?_⟩
  · obtain ⟨p,ok,tail,rfl⟩ := h.leading
    exact ⟨p,ok,tail ++ [d],rfl⟩
  · intro x mem
    rcases List.mem_append.mp mem with a|a
    · exact h.symbols x a
    cases List.mem_singleton.mp a
    exact .inl m
  · rw [h.shape]
    obtain ⟨p,ok,tail,rfl⟩ := h.final
    simp [tree_step ok]

theorem Digits.stepSep (h : Digits b ds xs) (m : d ∈ b.codes) :
    Digits b (ds ++ [95,d]) [make b.digits sep ds xs,separator,unit b.digit d] := by
  refine ⟨?_,⟨d,m,ds ++ [95],by simp⟩,?_,?_⟩
  · obtain ⟨p,ok,tail,rfl⟩ := h.leading
    exact ⟨p,ok,tail ++ [95,d],rfl⟩
  · intro x mem
    rcases List.mem_append.mp mem with a|a
    · exact h.symbols x a
    simp at a
    rcases a with rfl|rfl
    · exact .inr rfl
    · exact .inl m
  · rw [h.shape]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,tree,List.reverse_reverse]

theorem digits (b : Base) (h : Read c b.digits sep ds xs) : Digits b ds xs := by
  generalize eq : ds.length = n
  induction n using Nat.strongRecOn generalizing ds xs with
  | ind n ih =>
    obtain ⟨r,m,d⟩ := h.row
    have rules : productions c b.digits = [
        ⟨[],[.call b.digit []],.always⟩,
        ⟨[],[.call b.digits [.pass .Sep],.call b.digit []],.always⟩,
        ⟨[(.Sep,true)],[.call b.digits [.on .Sep],.call .NumericLiteralSeparator [],
          .call b.digit []],.always⟩] := by cases b <;> rfl
    rw [rules] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · obtain ⟨d,mem,rfl,rfl⟩ := d.last (digitTable b c)
      exact .initial _ mem
    · obtain ⟨a,_,_,_,rfl,rfl,prev,t⟩ := d.call (passed c)
      obtain ⟨d,mem,rfl,rfl⟩ := t.last (digitTable b c)
      exact (ih a.length (by simp at eq;omega) prev rfl).step mem
    · obtain ⟨a,_,_,_,rfl,rfl,prev,t⟩ := d.call (enabled ..)
      obtain ⟨_,_,rfl,rfl,last⟩ := t.single (show Glyph c .NumericLiteralSeparator [95] from rfl)
      obtain ⟨d,mem,rfl,rfl⟩ := last.last (digitTable b c)
      exact (ih a.length (by simp at eq;omega) prev rfl).stepSep mem

end Ecma262.Runtime.SourceAgreement.Localization.Numerals
