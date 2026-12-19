module

public import Ecma262.Runtime.RegExpEscapeAudit.Classes

@[expose] public section

namespace Ecma262.Runtime.RegExpEscapeAudit
open RegExp RegExp.Escape Grammar UTF16

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 390000

variable {p : CodePoint} {u : Unit16} {c : Config} {out : Units} {first : Bool}

def Syntax (c : Config) (p : CodePoint) :=
  lexical c .SyntaxCharacter [p] [] ∨ p.val = 47

def Control (c : Config) (p : CodePoint) (u : Unit16) :=
  lexical c .ControlEscape [single u] [] ∧ characterEscape u.val = p.val

def Special (c : Config) (p : CodePoint) :=
  p ∈ stringToCodePoints punctuators ∨ lexical c .WhiteSpace [p] [] ∨
  lexical c .LineTerminator [p] [] ∨ surrogate p

def Leading (c : Config) (first : Bool) (p : CodePoint) :=
  first = true ∧ (lexical c .DecimalDigit [p] [] ∨ lexical c .AsciiLetter [p] [])

/-- The ordered branches of EncodeForRegExpEscape, using generated
grammar productions and the specification's rendering and padding. -/
inductive Encoded (c : Config) (p : CodePoint) : Units → Prop
  | punctuation (yes : Syntax c p) : Encoded c p (92 :: encode p)
  | control {u : Unit16} (no : ¬Syntax c p) (table : Control c p u) : Encoded c p [92,u]
  | byte (no : ¬Syntax c p) (absent : ¬∃ u, Control c p u) (yes : Special c p)
      (small : p.val ≤ 255) (render : ∃ x, x = Number.ofInt p.val ∧ Number.ToString x base16 hexText) :
      Encoded c p ([92,120] ++ StringAudit.padded hexText 2 (lit "0") .start)
  | unicode (no : ¬Syntax c p) (absent : ¬∃ u, Control c p u) (yes : Special c p)
      (large : 255 < p.val) : Encoded c p ((encode p).flatMap JSON.unicodeEscape)
  | plain (no : ¬Syntax c p) (absent : ¬∃ u, Control c p u) (ordinary : ¬Special c p) :
      Encoded c p (encode p)

def emit (first : Bool) (p : CodePoint) :=
  if first && initialAlphaNumeric p then byteEscape p.val else encodeForRegExpEscape p

inductive Emits (c : Config) (first : Bool) (p : CodePoint) : Units → Prop
  | leading (yes : Leading c first p)
      (render : ∃ x, x = Number.ofInt p.val ∧ Number.ToString x base16 hexText)
      (two : hexText.val.length = 2) : Emits c first p ([92,120] ++ hexText.val)
  | rest {out : Units} (no : ¬Leading c first p) (other : Encoded c p out) : Emits c first p out

theorem ordinary_iff : Escape.control p.val = none ↔ ¬∃ u, Control c p u := by
  simp only [Control,←table (c := c)]
  cases Escape.control p.val <;> simp

theorem encode_eq (p : CodePoint) :
    encodeForRegExpEscape p =
    if delimiter p then 92 :: encode p
    else match Escape.control p.val with
      | some u => [92,u]
      | none => if protect p then
          if p.val ≤ 255 then byteEscape p.val else (encode p).flatMap JSON.unicodeEscape
        else encode p := by
  simp only [encodeForRegExpEscape,delimiter,protect,show Escape.unicodeEscape = JSON.unicodeEscape from
    funext unicode]
  rfl

theorem encoded_iff : Encoded c p out ↔ encodeForRegExpEscape p = out := by
  rw [encode_eq]
  have synt : delimiter p = true ↔ Syntax c p := delimiter_iff
  have special : protect p = true ↔ Special c p := protect_iff
  constructor
  · intro law
    cases law with
    | punctuation yes => rw [ite_eq_left (synt.mpr yes)]
    | control no row =>
      rw [ite_eq_right (mt synt.mp no), (table (c := c)).mpr row]
    | byte no absent yes small render =>
      obtain ⟨_,rfl,render⟩ := render
      have low := (protect_range (special.mpr yes) ((ordinary_iff (c := c)).mpr absent)).1
      rw [ite_eq_right (mt synt.mp no), (ordinary_iff (c := c)).mpr absent]
      simp only [ite_eq_left (special.mpr yes),ite_eq_left small,(pad low small render).2.2]
    | unicode no absent yes large =>
      rw [ite_eq_right (mt synt.mp no), (ordinary_iff (c := c)).mpr absent]
      simp only [ite_eq_left (special.mpr yes),ite_eq_right (Nat.not_le.mpr large)]
    | plain no absent ordinary =>
      rw [ite_eq_right (mt synt.mp no), (ordinary_iff (c := c)).mpr absent]
      simp only [ite_eq_right (mt special.mp ordinary)]
  · rintro rfl
    split
    · exact .punctuation (synt.mp (by assumption))
    next n =>
      have no := mt synt.mpr n
      cases row : Escape.control p.val with
      | some u => exact .control no ((table (c := c)).mp row)
      | none =>
        have absent := (ordinary_iff (c := c)).mp row
        simp only
        split
        next yes =>
          split
          next small =>
            obtain ⟨text,render⟩ := Number.ToString.total (Number.ofInt p.val) base16
            rw [(pad (protect_range yes row).1 small render).2.2]
            exact .byte no absent (special.mp yes) small ⟨_,rfl,render⟩
          next large =>
            exact .unicode no absent (special.mp yes) (Nat.lt_of_not_ge large)
        next ordinary => exact .plain no absent (mt special.mpr ordinary)

theorem emits_iff : Emits c first p out ↔ emit first p = out := by
  have spec : (first && initialAlphaNumeric p) = true ↔ Leading c first p := by
    rw [Bool.and_eq_true_iff,first_iff (c := c)]; rfl
  unfold emit
  constructor
  · intro law
    cases law with
    | leading yes render _ =>
      obtain ⟨_,rfl,render⟩ := render
      have range := first_range (Bool.and_eq_true_iff.mp (spec.mpr yes)).2
      rw [ite_eq_left (spec.mpr yes)]
      exact (pad range.1 range.2 render).2.1
    | rest no other =>
      rw [ite_eq_right (mt spec.mp no)]
      exact encoded_iff.mp other
  · rintro rfl
    split
    next yes =>
      have range := first_range (Bool.and_eq_true_iff.mp yes).2
      obtain ⟨text,render⟩ := Number.ToString.total (Number.ofInt p.val) base16
      have h := pad range.1 range.2 render
      rw [h.2.1]
      exact .leading (spec.mp yes) ⟨_,rfl,render⟩ h.1
    next no => exact .rest (mt spec.mpr no) (encoded_iff.mpr rfl)

/-- A complete spelling consists of one leading position, if any,
and the regular branch for all remaining positions. -/
inductive Spells (c : Config) : Bool → List CodePoint → Units → Prop
  | nil {first : Bool} : Spells c first [] []
  | cons {first : Bool} {p : CodePoint} : Emits c first p chunk → Spells c false rest tail →
      Spells c first (p :: rest) (chunk ++ tail)

def spell : Bool → List CodePoint → Units
  | _, [] => []
  | first, p :: ps => emit first p ++ ps.flatMap encodeForRegExpEscape

theorem ordinary (ps : List CodePoint) : spell false ps = ps.flatMap encodeForRegExpEscape := by
  cases ps <;> rfl

theorem spelling_iff {ps : List CodePoint} : Spells c first ps out ↔ spell first ps = out := by
  constructor
  · intro law
    induction law with
    | nil => rfl
    | cons head _ ih => rw [spell,emits_iff.mp head,←ordinary,ih]
  · rintro rfl
    induction ps generalizing first with
    | nil => exact .nil
    | cons p ps ih =>
      rw [spell,←ordinary]
      exact .cons (emits_iff.mpr rfl) ih

theorem escape_iff {s : JSString} :
    Spells c true (stringToCodePoints s) out ↔ RegExp.escape s = out := by
  rw [spelling_iff]
  unfold RegExp.escape
  cases stringToCodePoints s <;> rfl

end Ecma262.Runtime.RegExpEscapeAudit
