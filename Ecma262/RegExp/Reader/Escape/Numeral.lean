module

public import Ecma262.RegExp.Reader.Escape.Boundary
public import Ecma262.NumberRendering.Shortest

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Slashes
open Grammar PatternGrammar

def numeral (n : Nat) := (digits decimal n).map UTF16.single
def braces (ds : Source) : Source := 123 :: (ds ++ [125])
def short (ds : Source) : Source := 92 :: 47 :: braces ds

abbrev Digit (p : CodePoint) : Prop := 48 ≤ p.val ∧ p.val ≤ 57

inductive Decimal : Source → Prop
  | one {p} : Digit p → Decimal [p]
  | more {ds p} : Decimal ds → Digit p → Decimal (ds ++ [p])

theorem numeral_ok (n : Nat) : Decimal (numeral n) ∧ numeralValue 10 ((numeral n).map Fin.val) = n := by
  have ten : decimal.val = 10 := rfl
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let d := digit ⟨n % decimal.val,by rw [ten]; omega⟩
    have digit_eq : (UTF16.single d).val = 48 + n % 10 := by
      simp [d,digit,UTF16.single,ten,Nat.mod_lt _ (show 0 < 10 by decide)]
    have ok : Digit (UTF16.single d) := by unfold Digit; omega
    by_cases small : n < decimal.val
    · have one : numeral n = [UTF16.single d] := by
        unfold numeral
        rw [digits]; dsimp only
        rw [dite_eq_left small]; rfl
      rw [one]
      refine ⟨.one ok,?_⟩
      simp only [numeralValue,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,digit_eq,
        ite_eq_left (show 48+n%10 ≤ 57 by omega)]
      omega
    · have more : numeral n = numeral (n/decimal.val) ++ [UTF16.single d] := by
        unfold numeral
        rw [digits]; dsimp only
        rw [dite_eq_right small,List.map_append]; rfl
      obtain ⟨prev,val⟩ := ih (n/decimal.val) (by rw [ten]; omega)
      rw [more]
      refine ⟨.more prev ok,?_⟩
      unfold numeralValue at *
      rw [List.map_append,List.foldl_append,val]
      simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,digit_eq,
        ite_eq_left (show 48+n%10 ≤ 57 by omega)]
      rw [ten]
      omega

theorem fits (n : Nat) (h : n < 2^53) : (runSpelling 47 n).length < 2^53 := by
  have upper : n < decimal.val ^ 16 := Nat.lt_of_lt_of_le h (by decide)
  have bound := Number.Rendering.digits_length_le decimal n 16 (by decide) upper
  change (([92,47] : Units) ++ [123] ++ digits decimal n ++ [125]).length < _
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

def compact (n : Nat) (h : n < 2^53) : JSString := ⟨runSpelling 47 n,fits n h⟩

theorem compact_points (n : Nat) (h : n < 2^53) :
    (compact n h).val.map UTF16.single = short (numeral n) := by
  change (([92,47] : Units) ++ [123] ++ digits decimal n ++ [125]).map UTF16.single = _
  simp only [List.map_append]
  rfl

theorem compact_scan (n : Nat) (h : n < 2^53) :
    UTF16.stringToCodePoints (compact n h) = short (numeral n) := by
  have small : ∀ p ∈ short (numeral n), p.val < 128 := by
    have each {ds : Source} (ok : Decimal ds) : ∀ p ∈ ds, p.val < 128 := by
      induction ok with
      | one d => simp; exact Nat.lt_of_le_of_lt d.2 (by decide)
      | more _ d ih =>
        intro p hp
        rcases List.mem_append.mp hp with mem|endMem
        · exact ih _ mem
        · obtain rfl := List.mem_singleton.mp endMem
          exact Nat.lt_of_le_of_lt d.2 (by decide)
    intro p hp
    simp only [short,braces,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|hx|rfl <;> first | decide | exact each (numeral_ok n).1 p hx
  rw [← compact_points n h] at small ⊢
  unfold UTF16.stringToCodePoints
  generalize (compact n h).val = xs at small ⊢
  induction xs using UTF16.scan.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 u v rest yes _ =>
    have lo := yes.1.1
    have high : u.val < 128 := small _ (by rw [List.map_cons];exact .head _)
    omega
  | case4 u v rest no ih =>
    rw [UTF16.scan,dite_eq_right no,List.map_cons,List.map_cons]
    exact congrArg (List.cons (UTF16.single u)) (ih (fun p mem => small p (.tail _ mem)))

theorem compact_printable {ds : Source} (ok : Decimal ds) : Printable.Body (short ds) := by
  have first : Printable.Sequence (Printable.Piece false) [123] :=
    .snoc .nil (.plain 123 (by decide) (by decide) (by simp))
  have inside : Printable.Sequence (Printable.Piece false) ([123] ++ ds) := by
    have char {p : CodePoint} (d : Digit p) : Printable.Piece false [p] := by
      unfold Digit at d
      exact .plain p (by simp [Printable.NonTerminator]; omega) (by simp;omega) (by simp)
    induction ok with
    | one d => exact .snoc first (char d)
    | more _ d ih => rw [← List.append_assoc]; exact .snoc ih (char d)
  exact ⟨[92,47],([123] ++ ds) ++ [125],rfl,.escaped 47 (by decide),
    .snoc inside (.plain 125 (by decide) (by decide) (by simp))⟩

theorem suggested (n : Nat) (h : n < 2^53) (pos : 0 < n) :
    compact n h ∈ compressed (source n h) := by
  have len : (source n h).val.length = n := unit_length false n
  have same : (source n h).val = List.replicate n 47 := by
    change units false n = _
    clear len pos h
    induction n with
    | zero => rfl
    | succ n ih => rw [step,ih,List.replicate_succ];rfl
  have head : (source n h).val.headD 0 = 47 := by
    rw [same]
    cases n with
    | zero => contradiction
    | succ n => rw [List.replicate_succ]; rfl
  have all : (source n h).val.all (· == 47) = true := by
    rw [same]; exact List.all_eq_true.mpr (by simp)
  have notEmpty : (source n h).val.isEmpty = false := by
    rw [same]; simp [Nat.ne_of_gt pos]
  unfold compressed
  simp only [head,all,notEmpty,len,Bool.not_false,Bool.and_self,ite_true,fromUnits,
    dite_eq_left (fits n h)]
  exact .head _

end Ecma262.RegExp.Reader.Respell.Slashes
