module

public import Ecma262.RegExp.Reader.Escape.Periodic.Base
public import Ecma262.RegExp.Reader.Escape.Mixed.Encoding

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic
open Grammar Slashes UTF16

theorem grouped_length (body : Units) (n : Nat) (h : n < 2^53) :
    (grouped body n).length ≤ body.length + 22 := by
  have upper : n < decimal.val ^ 16 := Nat.lt_of_lt_of_le h (by decide)
  have bound := Number.Rendering.digits_length_le decimal n 16 (by decide) upper
  simp only [grouped,List.length_append,List.length_cons,List.length_nil]
  omega

theorem pair_length (n : Nat) (h : n < 2^53) : (pairSpelling n).length ≤ 34 :=
  grouped_length _ n h

theorem pair_fits (n : Nat) (h : n < 2^53) : (pairSpelling n).length < 2^53 :=
  Nat.lt_of_le_of_lt (pair_length n h) (by decide)

def pairOutput (n : Nat) (h : n < 2^53) : JSString := ⟨pairSpelling n,pair_fits n h⟩

theorem pair_points (n : Nat) (h : n < 2^53) :
    (pairOutput n h).val.map single = pairPoints n := by
  simp only [pairOutput,pairSpelling,grouped,List.map_append]
  rfl

private theorem numeral_digit {n : Nat} {p : CodePoint} (mem : p ∈ numeral n) : Digit p := by
  have each {xs : Source} (ok : Decimal xs) : ∀ q ∈ xs, Digit q := by
    induction ok with
    | one d => simpa using d
    | more _ d ih =>
      intro q h
      rcases List.mem_append.mp h with front|last
      · exact ih q front
      obtain rfl := List.mem_singleton.mp last
      exact d
  exact each (numeral_ok n).1 p mem

theorem scan_low (us : Units) (lowUnits : ∀ u ∈ us, u.val < 55296) :
    (scan us).map Read.point = us.map single := by
  induction us using scan.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 u v tail yes _ =>
    have low := yes.1.1
    have high := lowUnits u (.head _)
    omega
  | case4 u v tail no ih =>
    rw [scan,dite_eq_right no,List.map_cons,List.map_cons]
    exact congrArg (List.cons (single u)) (ih (fun v mem => lowUnits v (.tail _ mem)))

/-- The right parenthesis prevents the body's last code unit from
pairing with the suffix, including when it is a lone lead surrogate. -/
private theorem scan_before_close (body tail : Units) :
    scan (body ++ 41 :: tail) = scan body ++ scan (41 :: tail) := by
  induction body using scan.induct with
  | case1 => rfl
  | case2 u =>
    have no : ¬ (lead u ∧ trail 41) := fun h => (by decide : ¬ trail 41) h.2
    simp [scan,no]
  | case3 u v rest yes ih => simp only [List.cons_append,scan,dite_eq_left yes,ih]
  | case4 u v rest no ih =>
    simp only [List.cons_append] at ih
    simp only [List.cons_append,scan,dite_eq_right no,ih]

theorem grouped_scan (body : Units) (n : Nat) :
    (scan (grouped body n)).map Read.point =
      [40,63,58] ++ (scan body).map Read.point ++ (41 :: braces (numeral n)) := by
  let tail := (123 : Unit16) :: (digits decimal n ++ [125])
  have ascii : ∀ u ∈ (41 : Unit16) :: tail, u.val < 128 := by
    intro u hu
    simp only [tail,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|mem|rfl
    · decide
    · decide
    · have d := numeral_digit (n := n) (p := single u) (List.mem_map_of_mem mem)
      exact Nat.lt_of_le_of_lt d.2 (by decide)
    · decide
  have start (us : Units) : (scan ([40,63,58] ++ us)).map Read.point =
      [40,63,58] ++ (scan us).map Read.point := by cases us <;> rfl
  simp only [grouped,List.append_assoc,start]
  change [40,63,58] ++ (scan (body ++ 41 :: tail)).map Read.point = _
  rw [scan_before_close,List.map_append,scan_low _ (fun u h => Nat.lt_trans (ascii u h) (by decide))]
  simp only [tail,List.map_cons,List.map_append]
  rfl

theorem pair_scan_units (n : Nat) : (scan (pairSpelling n)).map Read.point = pairPoints n := by
  rw [pairSpelling,grouped_scan]
  rfl

theorem pair_scan (n : Nat) (h : n < 2^53) :
    stringToCodePoints (pairOutput n h) = pairPoints n := pair_scan_units n

theorem grouped_body {body : Source} (ok : Printable.Body body) (n : Nat) :
    Printable.Body ([40,63,58] ++ body ++ (41 :: braces (numeral n))) := by
  have start : Printable.Body [40,63,58] := by
    apply Printable.ordinary 40 [63,58] (by decide)
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  have last : Printable.Body (41 :: braces (numeral n)) := by
    apply Printable.ordinary _ _ (by decide)
    intro q mem
    simp only [braces,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|mem|rfl
    · decide
    · decide
    · have d := numeral_digit mem
      unfold Digit at d
      simp
      omega
    · decide
  exact Mixed.body_more (Mixed.body_more start ok) last

theorem pair_body (n : Nat) : Printable.Body (pairPoints n) := by
  exact grouped_body (Mixed.body_more
    (Mixed.lexical_piece (p := 8232) (by unfold Mixed.Simple; decide))
    (Mixed.lexical_piece (p := 8233) (by unfold Mixed.Simple; decide))) n

theorem grouped_literal (body : Units) (n : Nat) (fits : (grouped body n).length < 2^53)
    (ok : Printable.Body ((scan body).map Read.point)) {flags : JSString}
    (valid : validFlags flags = true) :
    Escape.literal ⟨grouped body n,fits⟩ flags := by
  apply Printable.lexical _ valid
  change Printable.Body ((scan (grouped body n)).map Read.point)
  rw [grouped_scan]
  exact grouped_body ok n

theorem pair_literal_flags (n : Nat) (h : n < 2^53) {flags : JSString}
    (valid : validFlags flags = true) : Escape.literal (pairOutput n h) flags := by
  apply Printable.lexical _ valid
  rw [pair_scan]
  exact pair_body n

theorem pair_literal (n : Nat) (h : n < 2^53) :
    Escape.literal (pairOutput n h) JSString.empty := pair_literal_flags n h rfl

end Ecma262.RegExp.Reader.Respell.Periodic
