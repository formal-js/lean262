module

public import Ecma262.Runtime.SubstitutionAudit.Positions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SubstitutionAudit
open Grammar Grammar.StringNumeric NumericText

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev Captures := List (Option JSString)
def Digit (d : Unit16) : Prop := 48 ≤ d.val ∧ d.val ≤ 57
instance (d : Unit16) : Decidable (Digit d) := by unfold Digit; infer_instance

variable {a b : Unit16} {tail : Units} {caps : Captures}

/-- Even a leading zero in a two-digit reference is significant for
consumption. Both possible digit strings use the actual StringToNumber
operation, with no dependence on the decimal rounding policy. -/
theorem decimal {s : JSString} (up : Choice) (valid : DecimalMV.Valid (s.val.map Fin.val))
    (short : 1 ≤ s.val.length ∧ s.val.length ≤ 2) :
    stringToNumber up s = Number.ofInt (DecimalMV.value (s.val.map Fin.val)) := by
  have digits : DecimalChars (s.val.map Fin.val) := by
    intro c mem
    have := valid c mem
    omega
  have clean := trim_body s [] (s.val.map Fin.val) [] (by simp) (by simp) (by simp)
    digits.plain.clean
  have ne : s.val.map Fin.val ≠ [] := by
    intro eq
    have h := congrArg List.length eq
    simp only [List.length_map,List.length_nil] at h
    omega
  exact Index.evaluated up s _ _ clean ne digits.no_base
    (Index.short_number up valid ne (by rw [List.length_map]; omega))

theorem one_digit (valid : Digit a) (up : Choice) :
    let s : JSString := ⟨[a],by simp⟩
    stringToNumber up s = Number.ofInt (a.val-48 : Nat) ∧
    Index.At (stringToNumber up s) (a.val-48) ∧ a.val-48 ≤ 9 := by
  intro s
  have d : DecimalMV.Valid (s.val.map Fin.val) := by simpa [s,DecimalMV.Valid,Digit] using valid
  have eq := decimal (s := s) up d (by simp [s])
  rw [show DecimalMV.value (s.val.map Fin.val) = a.val-48 by simp [s,DecimalMV.value]] at eq
  unfold Digit at valid
  rw [eq]
  exact ⟨rfl,Index.at_ofInt _ (by omega),by omega⟩

theorem two_digits (first : Digit a) (second : Digit b) (up : Choice) :
    let s : JSString := ⟨[a,b],by simp⟩
    let n := 10 * (a.val-48) + (b.val-48)
    stringToNumber up s = Number.ofInt n ∧ Index.At (stringToNumber up s) n ∧ n ≤ 99 := by
  intro s n
  have d : DecimalMV.Valid (s.val.map Fin.val) := by
    intro x hx
    simp [s] at hx
    rcases hx with rfl|rfl <;> assumption
  have eq := decimal (s := s) up d (by simp [s])
  rw [show DecimalMV.value (s.val.map Fin.val) = n by simp [s,n,DecimalMV.value]] at eq
  unfold Digit at first second
  rw [eq]
  unfold n
  exact ⟨rfl,Index.at_ofInt _ (by omega),by omega⟩

def capture (caps : Captures) (n : Nat) (ref : Units) : Units :=
  if h : 1 ≤ n ∧ n ≤ caps.length then
    (caps[n-1]'(by omega)).getD JSString.empty |>.val
  else ref

def numbered (first : Unit16) (rest : Units) (caps : Captures) : Units × Nat :=
  let i := first.val - 48
  let single := (capture caps i [36,first],1)
  match rest with
  | [] => single
  | second :: _ =>
    let n := 10*i + (second.val-48)
    if Digit second ∧ n ≤ caps.length then (capture caps n [36,first,second],2)
    else single

private theorem capture_eq (caps : Captures) (n : Nat) (ref : Units) :
    (if n = 0 then ref else match caps[n-1]? with
      | some value => (value.getD JSString.empty).val
      | none => ref) = capture caps n ref := by
  unfold capture
  split
  · rw [dite_eq_right (by omega)]
  · split
    · rename_i eq
      rw [List.getElem?_eq_some_iff] at eq
      obtain ⟨bound,eq⟩ := eq
      rw [dite_eq_left (by omega),eq]
    · rename_i eq
      rw [List.getElem?_eq_none_iff] at eq
      rw [dite_eq_right (by omega)]

private def select (caps : Captures) (n : Nat) (ref : Units) (width : Nat) : Units × Nat :=
  if n = 0 then (ref,width) else match caps[n-1]? with
    | some value => ((value.getD JSString.empty).val,width)
    | none => (ref,width)

private theorem selected (caps : Captures) (n : Nat) (ref : Units) (width : Nat) :
    select caps n ref width = (capture caps n ref,width) := by
  rw [←capture_eq,select]
  split <;> first | rfl | split <;> rfl

theorem numeric (a : Unit16) (rest : Units) (caps : Captures) :
    StringFn.numericRef a rest caps = numbered a rest caps := by
  cases rest with
  | nil => exact selected _ _ _ _
  | cons b rest =>
    let i := a.val - 48
    let n := 10 * i + (b.val - 48)
    let short := select caps i [36,a] 1
    change (if Digit b then if n ≤ caps.length then select caps n [36,a,b] 2 else short
            else short) = _
    unfold short
    rw [numbered, selected, selected]
    by_cases d : Digit b
    · simp only [d,ite_true,true_and,n,i]
    · simp only [d,ite_false,false_and,i]

end Ecma262.Runtime.SubstitutionAudit
