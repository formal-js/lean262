module

public import Ecma262.Runtime.StringInstances
public import Ecma262.Runtime.RegExpReplaceAudit.Match

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringAudit
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str require run_require rendered rendered_iff concat_value)
open CallAudit (followed_assoc)
open StringFn (Placement filler stringPad repeatString)

set_option maxRecDepth 8192
set_option maxHeartbeats 1650000
variable {δ : Dispatch} {r : Realm} {recv count target fill : Value} {side : Placement}
    {h f : Heap} {s : JSString} {out : Outcome Value}

def text (δ : Dispatch) (r : Realm) (recv : Value) : Effect JSString :=
  followed (require recv) fun _ => str δ r recv

theorem run_text : run δ (StringFn.coerce r recv) = text δ r recv := by
  simp only [text,str,StringFn.coerce,run_require,run_coercion,Bind.bind,run_bind]

def copies (us : Units) (n : Nat) : Units := (List.replicate n us).flatten

theorem copies_length (us : Units) (n : Nat) : (copies us n).length = us.length * n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    unfold copies at *
    simp [List.replicate_succ,ih,Nat.mul_succ,Nat.add_comm]

def repetition (s : JSString) : Extended → Effect Value
  | .inf _ => ReferenceRecords.failure .rangeError
  | .finite z => if z < 0 then ReferenceRecords.failure .rangeError
                 else rendered (copies s.val z.toNat)

private theorem emptyRender : rendered [] = success (.string JSString.empty) := by
  unfold rendered
  rw [show concatenate [] = success JSString.empty from concat_value JSString.empty,followed_success]

private theorem emptyCopies (n : Nat) : copies [] n = [] :=
  List.eq_nil_of_length_eq_zero (by rw [copies_length];simp)

def repeated (δ : Dispatch) (r : Realm) (recv count : Value) :=
  followed (text δ r recv) fun s =>
  followed (coercion δ (toIntegerOrInfinity r.options count)) (repetition s)

theorem run_repeat :
    run δ (repeatString r recv count) = repeated δ r recv count := by
  simp only [repeatString,Bind.bind,pure,repeated,run_bind,run_text,run_coercion]
  apply congrArg (followed _)
  funext source
  apply congrArg (followed _)
  funext n
  cases n with
  | inf => exact run_raise _
  | finite z =>
    by_cases neg : z < 0
    · simp only [neg,ite_true,run_raise,repetition]
    simp only [neg,ite_false,repetition]
    by_cases blank : z = 0 ∨ source.val = []
    · rw [ite_eq_left blank,run_done]
      rcases blank with rfl|blank
      · exact emptyRender.symm
      · rw [blank,emptyCopies,emptyRender]
    · rw [ite_eq_right blank,run_bind,joined]
      exact congrArg (followed _) (funext fun _ => run_done _)

/-- Once both conversions have completed, a finite nonnegative count
has a result exactly when the mathematical repetition is a String.
An oversized finite repeat has no specified result in this model. -/
theorem repeat_iff (s : JSString) (n : Nat) :
    (∃ final result, repetition s (.finite n) h final result) ↔ s.val.length * n < 2^53 := by
  simp only [repetition,show ¬(n : Int) < 0 by omega,ite_false,Int.toNat_natCast]
  constructor
  · rintro ⟨_,_,ok⟩
    obtain ⟨_,t,eq,_⟩ := rendered_iff.mp ok
    rw [← copies_length,←eq]
    exact t.property
  · intro bound
    rw [← copies_length] at bound
    exact ⟨h,_,rendered_iff.mpr ⟨rfl,⟨_,bound⟩,rfl,rfl⟩⟩

theorem filler_length (us : Units) (n : Nat) (ok : us ≠ []) :
    (filler us n).length = n := by
  have small := Nat.mod_lt n (List.length_pos_iff.mpr ok)
  rw [filler,List.length_append,show (List.replicate _ us).flatten.length = _ from
    copies_length us (n/us.length),List.length_take,Nat.min_eq_left (Nat.le_of_lt small),
    Nat.div_add_mod]

/-- A prefix of enough whole copies. Truncation is by code units,
even in the middle of an encoded supplementary code point. -/
theorem truncated (us : Units) (n : Nat) :
    filler us n = (copies us (n/us.length + 1)).take n := by
  have last (k : Nat) : List.replicate (k+1) us = List.replicate k us ++ [us] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      conv => rhs; rw [List.replicate_succ]
      exact congrArg (List.cons us) ih
  unfold copies filler
  rw [last,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
  have len := copies_length us (n/us.length)
  unfold copies at len
  have size : (List.replicate (n/us.length) us).flatten.length ≤ n := by
    rw [len]; exact Nat.mul_div_le _ _
  rw [List.take_append,List.take_of_length_le size,len,Nat.mod_eq_sub_mul_div]


def padded (s : JSString) (n : Nat) (fill : JSString) (side : Placement) : Units :=
  if n ≤ s.val.length ∨ fill.val = [] then s.val else
  let extra := filler fill.val (n - s.val.length)
  match side with
  | .start => extra ++ s.val
  | .«end» => s.val ++ extra

theorem padded_length (s : JSString) (n : Nat) (fill : JSString) (side : Placement) :
    (padded s n fill side).length =
      if fill.val = [] then s.val.length else max n s.val.length := by
  by_cases empty : fill.val = []
  · simp [padded,empty]
  by_cases short : n ≤ s.val.length
  · simp [padded,short,empty,Nat.max_eq_right short]
  cases side <;> simp [padded,empty,short,filler_length _ _ empty] <;> omega

theorem run_stringPad (s : JSString) (n : Nat) (fill : JSString) (side : Placement) :
    run δ (stringPad s n fill side) = concatenate (padded s n fill side) := by
  unfold stringPad padded
  split
  · exact (run_done _).trans (concat_value _).symm
  · cases side <;> exact joined _

theorem pad_exact {width : Nat} (small : width < 2^53) (s fill : JSString) (side : Placement) :
    ∃ output : JSString, output.val = padded s width fill side ∧
      StringInstances.Query δ h (stringPad s width fill side) output := by
  have bound : (padded s width fill side).length < 2^53 := by
    have valid := s.property
    rw [padded_length]; split <;> omega
  let output : JSString := ⟨_,bound⟩
  refine ⟨output,rfl,?_⟩
  intro final result
  change run δ _ h final result ↔ success output h final result
  rw [run_stringPad,show concatenate (padded s width fill side) = success output from concat_value output]

def padTo (δ : Dispatch) (r : Realm) (s : JSString) (n : Nat)
    (fill : Value) (side : Placement) : Effect Value :=
  if n ≤ s.val.length then success (.string s)
  else followed (if fill = .undefined then success (lit " ") else str δ r fill)
    fun t => rendered (padded s n t side)

def padding (δ : Dispatch) (r : Realm) (recv target fill : Value) (side : Placement) :=
  followed (text δ r recv) fun s =>
  followed (coercion δ (toIntegerOrInfinity r.options target)) fun n =>
  padTo δ r s (n.clamp (2^53-1)) fill side

/-- The default space is chosen after ToLength. Observe no filler
coercion when the receiver is already long enough. -/
theorem run_pad : run δ (StringFn.pad r recv target fill side) =
    padding δ r recv target fill side := by
  simp only [StringFn.pad,toLength,Bind.bind,pure,run_bind,run_text,run_coercion,run_done,
    coercion_bind,coercion,followed_assoc,followed_success,RegExpReplaceAudit.length_bits,
    padding,padTo,run_if,rendered,run_stringPad,str]
  apply congrArg (followed _)
  funext s
  apply congrArg (followed _)
  funext width
  split <;> first | rfl | skip
  split
  · rw [followed_success]
  · rfl

end Ecma262.Runtime.StringAudit
