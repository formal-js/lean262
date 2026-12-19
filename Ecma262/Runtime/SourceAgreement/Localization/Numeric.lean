module

public import Ecma262.Runtime.SourceAgreement.Localization.Radix

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization
open Grammar

namespace Numerals
open Lexical

private def simple (ds : List Nat) (xs : List Node) :=
  (∃ p, Decimal ds p ∧ xs = [make .DecimalLiteral clear ds p]) ∨
  (∃ p, Radix ds p ∧ xs = [make .NonDecimalIntegerLiteral sep ds p]) ∨
  (∃ tail, ds = 48 :: tail ∧ tail ≠ [] ∧ Oct tail ∧
    xs = [make .LegacyOctalIntegerLiteral clear ds (octalTree true tail.reverse)])

private def bigSuffix (ds : List Nat) (xs : List Node) :=
  (∃ p, Big ds p ∧ xs = [make .DecimalBigIntegerLiteral clear (ds ++ [110]) p]) ∨
  (∃ p, Radix ds p ∧ xs = [make .NonDecimalIntegerLiteral sep ds p,suffix])

private theorem forms (h : Read c .NumericLiteral clear ds xs) :
    simple ds xs ∨ ∃ a, ds = a ++ [110] ∧ bigSuffix a xs := by
  obtain ⟨r,m,b⟩ := h.row
  change r ∈ rulesNumericLiteral at m
  simp only [rulesNumericLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,rfl,k⟩ := b.only (noArgs ..)
    exact .inl (.inl ⟨_,decimalShape k,rfl⟩)
  · obtain ⟨_,rfl,k⟩ := b.only (noArgs ..)
    obtain ⟨_,rfl,dec⟩ := big k
    exact .inr ⟨_,rfl,.inl ⟨_,dec,rfl⟩⟩
  · obtain ⟨_,rfl,k⟩ := b.only (enabled ..)
    exact .inl (.inr (.inl ⟨_,radixShape k,rfl⟩))
  · obtain ⟨_,_,_,_,rfl,rfl,k,last⟩ := b.call (enabled ..)
    obtain ⟨rfl,rfl⟩ := last.endN
    exact .inr ⟨_,rfl,.inr ⟨_,radixShape k,rfl⟩⟩
  · obtain ⟨_,rfl,k⟩ := b.only (noArgs ..)
    obtain ⟨tail,eq,ne,oct,rfl⟩ := octalShape true k
    exact .inl (.inr (.inr ⟨tail,eq,ne,oct,rfl⟩))

private theorem bigWord (h : Big ds xs) : decimalWord ds :=
  fun d m => .inl (.inl (h.symbols d m))

private theorem legacyWord (h : Oct a) : decimalWord (48 :: a) := by
  intro d m
  rcases List.mem_cons.mp m with rfl|k
  · exact .inl (.inl (.inl (by unfold Dig;decide)))
  exact .inl (.inl (.inl (h.dec d k)))

private theorem bigSame (a : bigSuffix ds xs) (b : bigSuffix ds ys) : xs = ys := by
  rcases a with ⟨_,p,rfl⟩|⟨_,p,rfl⟩ <;> rcases b with ⟨_,q,rfl⟩|⟨_,q,rfl⟩
  · rw [p.shape,q.shape]
  · exact (q.nondecimal (bigWord p)).elim
  · exact (p.nondecimal (bigWord q)).elim
  · rw [p.same q]

private theorem simpleSame (a : simple ds xs) (b : simple ds ys) : xs = ys := by
  rcases a with ⟨_,p,rfl⟩|⟨_,p,rfl⟩|⟨_,rfl,ne,ok,rfl⟩ <;>
    rcases b with ⟨_,q,rfl⟩|⟨_,q,rfl⟩|⟨_,eq,neq,valid,rfl⟩
  · rw [p.same q]
  · exact (q.nondecimal p.codes).elim
  · subst ds;exact (p.noLegacy neq valid).elim
  · exact (p.nondecimal q.codes).elim
  · rw [p.same q]
  · subst ds;exact (p.nondecimal (legacyWord valid)).elim
  · exact (q.noLegacy ne ok).elim
  · exact (q.nondecimal (legacyWord ok)).elim
  · cases eq;rfl

private theorem noN (w : decimalWord ds) : 110 ∉ ds := by
  intro m
  have h := w 110 m
  unfold numericCode mantCode decCode Dig at h
  omega

private theorem exclude (a : simple (ds ++ [110]) xs) : False := by
  have no : 110 ∉ ds ++ [110] := by
    rcases a with ⟨_,p,_⟩|⟨_,p,_⟩|⟨_,eq,_,valid,_⟩
    · exact noN p.codes
    · exact p.noSuffix
    · rw [eq];exact noN (legacyWord valid)
  exact no (by simp)

/-- All five grammar alternatives, with both Sep parameter settings
and both legacy leading-zero cases. -/
theorem unique (c : Config) : Deterministic c .NumericLiteral clear := by
  intro ds xs ys x y
  rcases forms x with a|⟨_,rfl,a⟩ <;> rcases forms y with b|⟨_,eq,b⟩
  · exact simpleSame a b
  · subst ds;exact (exclude a).elim
  · exact (exclude b).elim
  · cases List.append_cancel_right eq
    exact bigSame a b

theorem numeric (c : Config) (ps : Source) : ¬Fork c .NumericLiteral [] (input ps) := by
  have tree (p : Parse c .NumericLiteral [] (input ps)) :
      ∃ xs, Read c .NumericLiteral clear (ps.map Fin.val) xs ∧
        root p = node .NumericLiteral (input ps) xs := by
    have body : Body c clear [.call .NumericLiteral []] (ps.map Fin.val) p.forest :=
      ⟨ps,rfl,[],by rw [List.append_nil];exact ⟨p,rfl⟩⟩
    obtain ⟨xs,eq,valid⟩ := body.only (noArgs ..)
    have singleton {ts} (d : Parse c .NumericLiteral [] ts) : d.forest = [root d] := by
      cases d with
      | call _ _ _ _ done => cases done;simp [Derivation.forest,root]
    rw [singleton p,make,spelling] at eq
    exact ⟨_,valid,(List.cons.inj eq).1⟩
  rintro ⟨p,q,ne⟩
  obtain ⟨_,a,x⟩ := tree p
  obtain ⟨_,b,y⟩ := tree q
  exact ne (by rw [x,y,unique c a b])

end Numerals

def remainingText : List NT :=
  [.StringLiteral,.TemplateHead,.TemplateMiddle,.TemplateTail,.NoSubstitutionTemplate]

theorem LexicalFork.text (h : LexicalFork c w) :
    ∃ t ∈ w, ∃ nt ∈ remainingText, Fork c nt [] (input t.text) := by
  obtain ⟨t,m,nt,kind,fork⟩ := Lexical.other h
  rcases List.mem_cons.mp kind with rfl|rem
  · exact (Numerals.numeric c _ fork).elim
  exact ⟨t,m,nt,rem,fork⟩

end Ecma262.Runtime.SourceAgreement.Localization
