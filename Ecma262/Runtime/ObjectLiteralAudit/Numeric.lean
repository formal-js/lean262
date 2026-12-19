module

public import Ecma262.Runtime.ObjectLiteralAudit.Source
public import Ecma262.IndexProof

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLiteralAudit
open LiteralObjects
open Grammar

variable {δ : Dispatch} {r : Realm} {h final : Heap} {out : Outcome Key}

private def Rendered (h : Heap) : {α : Type} → Command α → Heap → Outcome α → Prop
  | _,.format _ _,after,result | _,.bigText _ _,after,result =>
    after = h ∧ ∃ text, result = .ok text
  | _,_,_,_ => True

private theorem rendered {op : Command α} (step : Executes δ h op final answer) :
    Rendered h op final answer := by
  cases step <;> first | exact True.intro | exact ⟨rfl,_,rfl⟩

theorem number_iff (n : Number) :
    Runs δ h (numericName r (.number n)).eval final out ↔
      final = h ∧ ∃ s, Number.ToString n decimal s ∧ out = .ok (.str s) := by
  constructor
  · intro proof
    cases proof with
    | step cmd tail =>
      have result := rendered cmd
      simp only [Rendered] at result
      obtain ⟨rfl,⟨s,repr⟩,rfl⟩ := result
      cases tail
      exact ⟨rfl,s,repr,rfl⟩
  · rintro ⟨rfl,s,repr,rfl⟩
    exact .step (.format repr) .done

theorem bigint_iff (z : Int) :
    Runs δ h (numericName r (.bigint z)).eval final out ↔
      final = h ∧ ∃ s, BigInt.ToString z decimal s ∧ out = .ok (.str s) := by
  constructor
  · intro proof
    cases proof with
    | step cmd tail =>
      have result := rendered cmd
      simp only [Rendered] at result
      obtain ⟨rfl,⟨s,repr⟩,rfl⟩ := result
      cases tail
      exact ⟨rfl,s,repr,rfl⟩
  · rintro ⟨rfl,s,repr,rfl⟩
    exact .step (.bigText repr) .done

private theorem digits_safe (n : Nat) : 95 ∉ digits decimal n := by
  intro mem
  have units := (Index.digit_facts _ _ (NumberFormat.spells_digits n)).1 _
    (List.mem_map_of_mem mem)
  contradiction

private theorem decimal_safe (w : Number.Numeral) : 95 ∉ w.format decimal := by
  have ds := digits_safe w.s
  have take (i : Nat) : 95 ∉ (digits decimal w.s).take i :=
    fun mem => ds (List.mem_of_mem_take mem)
  have drop (i : Nat) : 95 ∉ (digits decimal w.s).drop i :=
    fun mem => ds (List.mem_of_mem_drop mem)
  have rest := drop 1
  rw [List.drop_one] at rest
  unfold Number.Numeral.format
  dsimp only
  repeat' split
  all_goals simp [digits_safe,List.mem_replicate,take,drop,rest]

private theorem number_safe (repr : Number.ToString n decimal s) : 95 ∉ s.val := by
  cases n with
  | nan => rw [show s.val = [78,97,78] from repr]; decide
  | inf neg => cases neg <;> simp [Number.ToString] at repr <;> simp [repr]
  | finite sign mag =>
    simp only [Number.ToString] at repr
    split at repr
    · simp [repr]
    · obtain ⟨w,_,_,text⟩ := repr
      cases sign <;> simp [text,decimal_safe]

private theorem bigint_safe (repr : BigInt.ToString z decimal s) : 95 ∉ s.val := by
  rw [show s.val = BigInt.render z decimal from repr]
  unfold BigInt.render
  split <;> simp [digits_safe]


private theorem not_proto {s : JSString} (safe : 95 ∉ s.val) :
    (Key.str s == key "__proto__") = false := by
  apply beq_eq_false_iff_ne.mpr
  intro eq
  change Key.str s = Key.str (lit "__proto__") at eq
  rw [Key.str.inj eq] at safe
  exact safe (by decide)

/-- The runtime and early error tests agree for every successful key
evaluation, even when the chosen decimal spelling is not unique. A
computed key is always excluded, whatever the result of ToPropertyKey. -/
theorem Origin.setter (source : Origin r node name)
    (ran : Runs δ h (name.denote r).eval final (.ok k)) (json : Bool) (expr : IR.Code) :
    protoSetter json (name.denote r).computed k =
      (!json && staticProtoSetter (.pair name expr)) := by
  have number {n : Number} (ran : Runs δ h (numericName r (.number n)).eval final (.ok k)) :
      protoSetter json false k = (!json && false) := by
    obtain ⟨_,_,repr,eq⟩ := (number_iff _).mp ran
    cases eq
    have absent := not_proto (number_safe repr)
    change (!json && !false && (_ == key "__proto__")) = (!json && false)
    rw [absent]
    simp
  cases source with
  | number => exact number ran
  | decimal =>
    rename_i ds _ _ _ _ _ _ _
    simp only [IR.PropName.denote] at ran ⊢
    split at ran
    · exact number ran
    · exact False.elim (EnvironmentRecords.no_required ran)
  | bigint =>
    obtain ⟨_,_,repr,eq⟩ := (bigint_iff _).mp ran
    cases eq
    have absent := not_proto (bigint_safe repr)
    change (!json && !false && (_ == key "__proto__")) = (!json && false)
    rw [absent]
    simp
  | identifier | quoted =>
    unfold decoded at *
    split at ran
    · rename_i small
      rw [dite_eq_left small]
      cases ran
      cases json <;> rfl
    · exact False.elim (EnvironmentRecords.no_required ran)
  | computed => cases json <;> rfl

end Ecma262.Runtime.ObjectLiteralAudit
