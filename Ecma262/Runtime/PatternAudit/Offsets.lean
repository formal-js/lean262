module

public import Ecma262.RegExp.Input

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Pattern characters, UTF-16 boundaries and inverse index conversion. -/
namespace Ecma262.Runtime.PatternAudit
open RegExp UTF16

def point : (m : Mode) → m.Character → CodePoint
  | .bmp, c => single c
  | .unicode, c | .unicodeSets, c => c

/-- The same interpretation is used to parse a pattern and to run it on a string. -/
theorem points (m : Mode) (s : JSString) :
    (characters m s).map (point m) = text s (hasEitherUnicodeFlag m) := by
  cases m with
  | bmp => rfl
  | unicode | unicodeSets =>
    change (stringToCodePoints s).map id = stringToCodePoints s
    rw [List.map_id]

theorem roundtrip (m : Mode) (s : JSString) :
    (characters m s).flatMap (fun c => encode (point m c)) = s.val := by
  cases m with
  | bmp =>
    change s.val.flatMap (fun c => encode (single c)) = _
    simp [encode_single]
  | unicode | unicodeSets =>
    change ((scan s.val).map Read.point).flatMap encode = _
    simpa only [List.flatMap_map, Function.comp_def] using scan_roundtrip s.val

private def widths (rs : List Read) : Prop :=
  ∀ r ∈ rs, (encode r.point).length = r.count ∧ 0 < r.count ∧ r.count ≤ 2

private theorem scan_widths (us : Units) : widths (scan us) := by
  unfold widths
  induction us using scan.induct with
  | case1 => simp [scan]
  | case2 u => simp [scan, readOne, encode_single]
  | case3 u v rest h ih => simp [scan, h, encode_pair]; exact ih
  | case4 u v rest h ih => simp [scan, h, readOne, encode_single]; exact ih

private def width (rs : List Read) (i : Nat) := ((rs.take i).map Read.count).sum

private theorem measured (rs : List Read) (good : widths rs) (i : Nat) :
    ((rs.take i).flatMap (fun r => encode r.point)).length = width rs i := by
  induction rs generalizing i with
  | nil => simp [width]
  | cons r rs ih =>
    cases i with
    | zero => simp [width]
    | succ i =>
      have a := (good r (by simp)).1
      have b := ih (fun x hx => good x (by simp [hx])) i
      simp [width] at b ⊢
      rw [a,b]

def offset (m : Mode) (s : JSString) (i : Nat) :=
  if hasEitherUnicodeFlag m then getStringIndex s i else i

/-- Every matcher boundary is measured by re-encoding the exact matched prefix. -/
theorem prefixLength (m : Mode) (s : JSString) (i : Nat) (le : i ≤ (characters m s).length) :
    (((characters m s).take i).flatMap (fun c => encode (point m c))).length = offset m s i := by
  cases m with
  | bmp =>
    change i ≤ s.val.length at le
    change ((s.val.take i).flatMap (fun c => encode (single c))).length = i
    simp [encode_single, Nat.min_eq_left le]
  | unicode | unicodeSets =>
    change ((((scan s.val).map Read.point).take i).flatMap encode).length = width (scan s.val) i
    simpa only [← List.map_take, List.flatMap_map, Function.comp_def] using
      measured _ (scan_widths s.val) i

theorem endOffset (m : Mode) (s : JSString) :
    offset m s (characters m s).length = s.val.length := by
  rw [← prefixLength m s _ (Nat.le_refl _), List.take_length, roundtrip]

private theorem invert (rs : List Read) (good : widths rs) (i : Nat) (hi : i ≤ rs.length) :
    inputIndex rs (width rs i) = i := by
  induction rs generalizing i with
  | nil => simp at hi; subst i; rfl
  | cons r rs ih =>
    have pos := (good r (by simp)).2.1
    cases i with
    | zero => simp [inputIndex, width, pos]
    | succ i =>
      have e := ih (fun x hx => good x (by simp [hx])) i (by simpa using hi)
      have step : width (r::rs) (i+1) = r.count + width rs i := by simp [width]
      rw [step, inputIndex, ite_eq_right (by omega), Nat.add_sub_cancel_left, e, Nat.add_comm]

private theorem locate (rs : List Read) (good : widths rs) (i : Nat)
    (hi : i ≤ width rs rs.length) :
    let q := inputIndex rs i
    width rs q ≤ i ∧ i ≤ width rs q + 1 ∧ (q = rs.length ∨ i < width rs (q+1)) := by
  induction rs generalizing i with
  | nil => simp [width] at hi; subst i; decide
  | cons r rs ih =>
    have max := (good r (by simp)).2.2
    have step (k : Nat) : width (r::rs) (k+1) = r.count + width rs k := by simp [width]
    rw [List.length_cons, step] at hi
    dsimp only
    rw [inputIndex]
    split
    · simp [width]; omega
    · have next := ih (fun x hx => good x (by simp [hx])) (i-r.count) (by omega)
      rw [Nat.add_comm 1, step, step, List.length_cons]
      dsimp only at next
      omega

theorem inverse (m : Mode) (s : JSString) (i : Nat) (hi : i ≤ (characters m s).length)
    (bound : offset m s i ≤ s.val.length) :
    (position m s (offset m s i) bound).val = i := by
  cases m with
  | bmp => rfl
  | unicode | unicodeSets =>
    change i ≤ ((scan s.val).map Read.point).length at hi
    rw [List.length_map] at hi
    exact invert _ (scan_widths _) _ hi

/-- The code unit at the requested index comes from precisely this character.
Only the trailing unit of a surrogate pair can have a nonzero displacement. -/
theorem containing (m : Mode) (s : JSString) (i : Nat) (hi : i ≤ s.val.length) :
    let q := (position m s i hi).val
    offset m s q ≤ i ∧ i ≤ offset m s q + 1 ∧
      (q = (characters m s).length ∨ i < offset m s (q+1)) := by
  have size : width (scan s.val) (scan s.val).length = s.val.length := by
    rw [← measured _ (scan_widths _), List.take_length, scan_roundtrip]
  cases m with
  | bmp =>
    change i ≤ i ∧ i ≤ i+1 ∧ (i = s.val.length ∨ i < i+1)
    omega
  | unicode | unicodeSets =>
    have h := locate _ (scan_widths s.val) i (by omega)
    change _ ∧ _ ∧ (_ = ((scan s.val).map Read.point).length ∨ _)
    rw [List.length_map]
    exact h

def segment (m : Mode) (s : JSString) (a b : Nat) :=
  (((characters m s).drop a).take (b-a)).flatMap (fun c => encode (point m c))

private theorem splitAtOffset (m : Mode) (s : JSString) (a b : Nat)
    (ab : a ≤ b) (_bound : b ≤ (characters m s).length) :
    ((characters m s).take b).flatMap (fun c => encode (point m c)) =
      ((characters m s).take a).flatMap (fun c => encode (point m c)) ++ segment m s a b := by
  unfold segment
  rw [← List.flatMap_append, ← List.take_add, Nat.add_sub_of_le ab]

theorem measureSegment (m : Mode) (s : JSString) (a b : Nat)
    (ab : a ≤ b) (bound : b ≤ (characters m s).length) :
    offset m s b = offset m s a + (segment m s a b).length := by
  rw [← prefixLength _ _ _ bound, splitAtOffset _ _ _ _ ab bound, List.length_append,
    prefixLength _ _ _ (Nat.le_trans ab bound)]

theorem monotone (m : Mode) (s : JSString) {a b : Nat}
    (ab : a ≤ b) (bound : b ≤ (characters m s).length) : offset m s a ≤ offset m s b := by
  rw [measureSegment _ _ _ _ ab bound]; omega

theorem bounded (m : Mode) (s : JSString) {a : Nat}
    (le : a ≤ (characters m s).length) : offset m s a ≤ s.val.length := by
  rw [← endOffset m s]; exact monotone _ _ le (Nat.le_refl _)

theorem increasing (m : Mode) (s : JSString) {a b : Nat}
    (ab : a < b) (bound : b ≤ (characters m s).length) : offset m s a < offset m s b := by
  have le := Nat.le_trans (Nat.le_of_lt ab) bound
  apply Nat.lt_of_le_of_ne (monotone _ _ (Nat.le_of_lt ab) bound)
  intro e
  have ia := inverse _ _ _ le (bounded m s le)
  have ib := inverse _ _ _ bound (bounded m s bound)
  simp only [e] at ia
  exact Nat.ne_of_lt ab (ia.symm.trans ib)

/-- The start reported by RegExpBuiltinExec is the offset of the input
index containing lastIndex. -/
theorem matchStart_offset (m : Mode) (s : JSString) (i : Nat) (hi : i ≤ s.val.length) :
    matchStart s (hasEitherUnicodeFlag m) i = offset m s (position m s i hi).val := by
  cases m <;> rfl

/-- Re-encoding an arbitrary matched character interval gives the original
code units verbatim, even at lone surrogates or between the halves in BMP mode. -/
theorem slice (m : Mode) (s : JSString) (a b : Nat)
    (ab : a ≤ b) (bound : b ≤ (characters m s).length) :
    (s.val.drop (offset m s a)).take (offset m s b - offset m s a) = segment m s a b := by
  have first : s.val.take (offset m s b) =
      ((characters m s).take b).flatMap (fun c => encode (point m c)) := by
    rw [← prefixLength m s b bound]
    conv => lhs; arg 2; rw [← roundtrip m s, ← List.take_append_drop b (characters m s),
      List.flatMap_append]
    exact List.take_left
  rw [← List.drop_take, first, splitAtOffset _ _ _ _ ab bound,
    ← prefixLength _ _ _ (Nat.le_trans ab bound), List.drop_left]


/-- The boundary after a lead and before a trail, inspected directly in the
original string. A lone lead, a lone trail and the end boundary are excluded. -/
def interior (us : Units) : Nat → Prop
  | 0 => False
  | i + 1 => ∃ u v, us[i]? = some u ∧ us[i+1]? = some v ∧ lead u ∧ trail v

private theorem shift (u : Unit16) (us : Units) (i : Nat) :
    interior (u::us) (i+2) ↔ interior us (i+1) := by simp [interior]

private theorem move (r : Read) (rs : List Read) (i : Nat) :
    width (r::rs) (inputIndex (r::rs) (i+r.count)) =
      r.count + width rs (inputIndex rs i) := by
  rw [inputIndex, ite_eq_right (by omega), Nat.add_sub_cancel, Nat.add_comm 1]
  simp [width]

private theorem skew (us : Units) (i : Nat) (hi : i ≤ us.length) :
    width (scan us) (inputIndex (scan us) i) < i ↔ interior us i := by
  induction us using scan.induct generalizing i with
  | case1 => simp at hi; subst i; simp [interior]
  | case2 u =>
    match i with
    | 0 => simp [interior]
    | 1 => simp [scan, readOne, inputIndex, width, interior]
    | _+2 => simp at hi
  | case3 u v rest h ih =>
    rw [scan,dite_eq_left h]
    let r : Read := ⟨pair u v h,2,false⟩
    have plus (j : Nat) :
        width (r::scan rest) (inputIndex (r::scan rest) (j+2)) =
          2 + width (scan rest) (inputIndex (scan rest) j) := move r _ j
    match i with
    | 0 => simp [interior]
    | 1 => simp [inputIndex,width,interior,h]
    | 2 =>
      rw [plus 0,shift]
      have no : ¬lead v := by have := h.2; unfold lead trail at *; omega
      simp [interior,no]
    | i+3 =>
      rw [plus (i+1),shift,shift, Nat.add_comm 2,Nat.add_lt_add_iff_right]
      exact ih _ (by simp at hi; omega)
  | case4 u v rest h ih =>
    rw [scan,dite_eq_right h]
    let rs := scan (v::rest)
    have plus (j : Nat) :
        width (readOne u::rs) (inputIndex (readOne u::rs) (j+1)) =
          1 + width rs (inputIndex rs j) := move _ _ j
    match i with
    | 0 => simp [interior]
    | 1 => rw [plus 0]; simp [interior,h]
    | i+2 =>
      rw [plus (i+1),shift,Nat.add_comm 1]
      exact (Nat.add_lt_add_iff_right (k := 1)).trans (ih _ (by simp at hi ⊢; omega))

theorem interior_iff (m : Mode) (s : JSString) (i : Nat) (hi : i ≤ s.val.length) :
    offset m s (position m s i hi).val < i ↔
      hasEitherUnicodeFlag m = true ∧ interior s.val i := by
  cases m with
  | bmp => exact iff_of_false (Nat.lt_irrefl i) (by simp [hasEitherUnicodeFlag])
  | unicode | unicodeSets => exact (skew s.val i hi).trans (and_iff_right rfl).symm

end Ecma262.Runtime.PatternAudit
