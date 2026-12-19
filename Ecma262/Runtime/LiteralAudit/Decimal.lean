module

public import Ecma262.Runtime.LiteralAudit.Digits

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralAudit
open Grammar NumericText StringNumeric
open SourceAgreement.Localization
open SourceAgreement.Localization.Numerals

variable {ds : List Nat} {c : Config} {xs : List Node} {e : Int} {mv : DecimalMV}

inductive ExponentMV : List Nat → Int → Prop
  | absent : ExponentMV [] 0
  | present (indicator : d = 69 ∨ d = 101) (signed : sign ys = (neg,exponentDigits))
      (valid : DecimalMV.Valid exponentDigits) (ne : exponentDigits ≠ []) :
      ExponentMV (d :: ys) (Number.signed neg (DecimalMV.value exponentDigits))

theorem ExponentMV.scanner (exp : ExponentMV ds e) : ExponentText ds e := by
  cases exp with
  | absent => exact .absent
  | present m s v ne =>
    refine .present m ?_
    unfold signedInteger
    rw [s]
    simp [read_decimal _ v ne]

private theorem signed_parts (h : Read c .SignedInteger sep ds xs) :
    ∃ neg digits, sign (removeSeparators ds) = (neg,digits) ∧
      DecimalMV.Valid digits ∧ digits ≠ [] := by
  obtain ⟨r,m,b⟩ := h.row
  change r ∈ rulesSignedInteger at m
  simp only [rulesSignedInteger,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · obtain ⟨_,rfl,sub⟩ := b.only (passed c)
    have d := Numerals.digits .dec sub
    have ok := decimal_codes d.decLetters d.first
    exact ⟨false,_,sign_decimal ok.1,ok⟩
  · obtain ⟨_,_,rfl,rfl,rest⟩ := b.chars
    obtain ⟨_,rfl,sub⟩ := rest.only (passed c)
    have d := Numerals.digits .dec sub
    exact ⟨false,_,rfl,decimal_codes d.decLetters d.first⟩
  obtain ⟨_,_,rfl,rfl,rest⟩ := b.chars
  obtain ⟨_,rfl,sub⟩ := rest.only (passed c)
  have d := Numerals.digits .dec sub
  exact ⟨true,_,rfl,decimal_codes d.decLetters d.first⟩

abbrev exponentAtom : Atom := .opt (.call .ExponentPart [.on .Sep])

theorem exponent (h : Body c Lexical.clear [exponentAtom] ds xs) :
    ∃ e, ExponentMV (removeSeparators ds) e := by
  rcases h.opt with no|yes
  · obtain ⟨rfl,_⟩ := no.done
    exact ⟨0,.absent⟩
  obtain ⟨_,_,t⟩ := yes.only (enabled ..)
  obtain ⟨r,m,b⟩ := t.row
  change r ∈ rulesExponentPart at m
  cases List.mem_singleton.mp m
  obtain ⟨d,mem,_,_,rfl,_,last⟩ := b.glyph (exponentTable c)
  obtain ⟨_,_,sub⟩ := last.only (passed c)
  obtain ⟨neg,ds,s,v,ne⟩ := signed_parts sub
  simp at mem
  rw [remove_cons (by omega)]
  exact ⟨_,.present mem.symm s v ne⟩

/-- MV after separator erasure. The coefficient and exponent together
denote (MV(whole) + MV(fraction) × 10⁻ⁿ) × 10ᵉ exactly, where n counts
only the fraction's digits. See decimalParts_coefficient. -/
inductive DecimalForm : List Nat → DecimalMV → Prop
  | parts {ds w f : List Nat} {dot : Bool} {ending : List Nat} {e : Int} (spell : removeSeparators ds = mantissa w f dot ++ ending)
      (whole : DecimalMV.Valid w) (fraction : DecimalMV.Valid f)
      (nodot : dot = false → f = []) (ne : w ++ f ≠ []) (exp : ExponentMV ending e) :
      DecimalForm ds (decimalParts w f e)

theorem DecimalForm.valid (form : DecimalForm ds mv) : DecimalMV.Valid mv.digits := by
  cases form with
  | parts _ w f =>
    exact fun d m => (List.mem_append.mp m).elim (w d) (f d)

theorem DecimalForm.scanner (form : DecimalForm ds mv) (choice : Choice) :
    decimalNumber choice (removeSeparators ds) = some (mv.round choice) := by
  cases form with
  | @parts w f dot ending e spell whole fraction nodot ne exp =>
    have head : ∃ d tail, removeSeparators ds = d :: tail ∧ 46 ≤ d ∧ d ≤ 57 := by
      rw [spell]
      cases w with
      | nil =>
        cases dot
        · simp [nodot rfl] at ne
        · exact ⟨46,_,rfl,by decide,by decide⟩
      | cons d tail =>
        have m := whole d (.head _)
        cases dot <;> exact ⟨d,_,rfl,by omega,by omega⟩
    have pos : sign (removeSeparators ds) = (false,mantissa w f dot ++ ending) := by
      rw [←spell]
      obtain ⟨d,tail,eq,lo,hi⟩ := head
      rw [eq]
      unfold sign
      split <;> first | rfl | (rename_i h; cases h; contradiction)
    exact decimal_scanner choice whole fraction nodot ne exp.scanner pos

theorem DecimalForm.rounding (form : DecimalForm ds mv) (choice : Choice) :
    let (coeff,power) := mv.chosen choice
    Number.NumberFor (coeff*10^power.toNat : Nat) (10^(-power).toNat) (mv.round choice) :=
  DecimalMV.round_correct _ _ form.valid

private theorem fraction_parts (h : Body c Lexical.clear
    [.call .DecimalDigits [.on .Sep],exponentAtom] ds xs) :
    ∃ f ending e, removeSeparators ds = f ++ ending ∧
      DecimalMV.Valid f ∧ f ≠ [] ∧ ExponentMV ending e := by
  obtain ⟨a,b,_,_,rfl,_,d,t⟩ := h.call (enabled ..)
  have dig := Numerals.digits .dec d
  obtain ⟨v,ne⟩ := decimal_codes dig.decLetters dig.first
  obtain ⟨e,ok⟩ := exponent t
  exact ⟨_,_,e,remove_append a b,v,ne,ok⟩

theorem decimal_form (h : Read c .DecimalLiteral Lexical.clear ds xs) :
    ∃ mv, DecimalForm ds mv := by
  obtain ⟨r,m,b⟩ := h.row
  change r ∈ rulesDecimalLiteral at m
  simp only [rulesDecimalLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · obtain ⟨_,_,_,_,rfl,_,left,rest⟩ := b.call (noArgs ..)
    have w := whole left
    obtain ⟨a,ne⟩ := decimal_codes w.symbols w.leading
    obtain ⟨_,_,rfl,_,more⟩ := rest.chars
    rcases more.opt with no|yes
    · obtain ⟨_,ok⟩ := exponent no
      exact ⟨_,.parts (dot := true) (f := []) (by rw [remove_append];simp [mantissa,removeSeparators])
        a (by simp [DecimalMV.Valid]) (by simp) (by simp [ne]) ok⟩
    obtain ⟨_,_,_,spell,f,_,ok⟩ := fraction_parts yes
    refine ⟨_,.parts (dot := true) ?_ a f (by simp) (by simp [ne]) ok⟩
    rw [remove_append,List.singleton_append,remove_cons (by decide),spell]
    simp [mantissa]
  · obtain ⟨_,_,rfl,_,more⟩ := b.chars
    obtain ⟨_,_,_,spell,f,ne,ok⟩ := fraction_parts more
    refine ⟨_,.parts (w := []) (dot := true) ?_ (by simp [DecimalMV.Valid]) f
      (by simp) (by simp [ne]) ok⟩
    rw [List.singleton_append,remove_cons (by decide),spell]
    rfl
  obtain ⟨_,_,_,_,rfl,_,left,rest⟩ := b.call (noArgs ..)
  have w := whole left
  obtain ⟨a,ne⟩ := decimal_codes w.symbols w.leading
  obtain ⟨_,ok⟩ := exponent rest
  exact ⟨_,.parts (dot := false) (f := []) (remove_append _ _) a
    (by simp [DecimalMV.Valid]) (by simp) (by rw [List.append_nil]; exact ne) ok⟩

end Ecma262.Runtime.LiteralAudit
