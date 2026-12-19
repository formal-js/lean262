module

public import Ecma262.Runtime.StringAudit.Results

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringAudit
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (concat_ok concat_error concat_value rendered)
open StringFn (uint16CodeUnit fromCharCode fromCodePoint)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm}

/-- Each argument is converted after the previous intermediate
string-concatenation. The relation carries a bounded String at every
step, even though the executable loops only allocate it once. -/
def charCodes (δ : Dispatch) (r : Realm) : JSString → List Value → Effect JSString
  | s, [] => success s
  | s, next :: rest =>
    followed (coercion δ (toIntegerOrInfinity r.options next)) fun n =>
    followed (concatenate (s.val ++ [uint16CodeUnit n])) fun t => charCodes δ r t rest

def codePoints (δ : Dispatch) (r : Realm) : JSString → List Value → Effect JSString
  | s, [] => success s
  | s, next :: rest =>
    followed (coercion δ (toNumber r.options next)) fun n =>
    if n.isIntegral ∧ 0 ≤ n.intForBits then
      if h : n.intForBits.toNat < 0x110000 then
        followed (concatenate (s.val ++ UTF16.encode ⟨n.intForBits.toNat,h⟩))
          fun t => codePoints δ r t rest
      else ReferenceRecords.failure .rangeError
    else ReferenceRecords.failure .rangeError

theorem oversized {us : Units} (large : ¬ us.length < 2^53) :
    concatenate us = unavailable := by
  funext h f out
  apply propext
  refine iff_false_intro ?_
  intro ok
  cases out with
  | ok s =>
    obtain ⟨_,eq⟩ := concat_ok.mp ok
    exact large (eq ▸ s.property)
  | error e => exact concat_error ok

private theorem append_step (s : JSString) (chunk : Units)
    (next : Units → Nat → Program JSString) (spec : JSString → Effect JSString)
    (ih : ∀ t : JSString, run δ (next t.val.reverse t.val.length) = spec t) :
    run δ (if s.val.length + chunk.length < 2^53 then
        next (chunk.reverse ++ s.val.reverse) (s.val.length + chunk.length)
      else buildString (chunk.reverse ++ s.val.reverse).reverse) =
    followed (concatenate (s.val ++ chunk)) spec := by
  rw [←List.reverse_append,←List.length_append,List.reverse_reverse]
  split
  · rename_i bound
    let t : JSString := ⟨s.val ++ chunk,bound⟩
    rw [show concatenate (s.val ++ chunk) = success t from concat_value t,followed_success]
    exact ih t
  · rename_i large
    rw [joined,oversized large]
    funext h f out
    apply propext
    exact ⟨fun bad => bad.elim,fun
      | .inl ⟨_,_,bad,_⟩ => bad.elim
      | .inr ⟨_,bad,_⟩ => bad.elim⟩

theorem charCodes_loop (s : JSString) (args : List Value) :
    run δ (fromCharCode.loop r s.val.reverse s.val.length args) =
      charCodes δ r s args := by
  induction args generalizing s with
  | nil => rw [fromCharCode.loop,charCodes,List.reverse_reverse,joined,concat_value]
  | cons next rest ih =>
    rw [fromCharCode.loop,charCodes]
    change run δ (Program.bind _ _) = _
    rw [run_bind,run_coercion]
    apply congrArg (followed _)
    funext n
    have step := append_step s [uint16CodeUnit n]
      (fun rev size => fromCharCode.loop r rev size rest) (fun t => charCodes δ r t rest) ih
    exact step

theorem codePoints_loop (s : JSString) (args : List Value) :
    run δ (fromCodePoint.loop r s.val.reverse s.val.length args) =
      codePoints δ r s args := by
  induction args generalizing s with
  | nil => rw [fromCodePoint.loop,codePoints,List.reverse_reverse,joined,concat_value]
  | cons next rest ih =>
    rw [fromCodePoint.loop,codePoints]
    change run δ (Program.bind _ _) = _
    rw [run_bind,run_coercion]
    apply congrArg (followed _)
    funext n
    by_cases integral : n.isIntegral = true
    · by_cases neg : n.intForBits < 0
      · simp only [integral,neg,ite_true,true_and,ite_false,show ¬0 ≤ n.intForBits by omega]
        exact run_raise _
      simp only [integral,neg,ite_false,ite_true,true_and,show 0 ≤ n.intForBits by omega]
      split
      · rename_i bound
        exact append_step s (UTF16.encode ⟨n.intForBits.toNat,bound⟩)
          (fun rev size => fromCodePoint.loop r rev size rest) (fun t => codePoints δ r t rest) ih
      · exact run_raise _
    · simp only [integral]
      exact run_raise _

theorem run_fromCharCode (args : List Value) :
    run δ (stringStatic r .fromCharCode args) =
      followed (charCodes δ r JSString.empty args) fun s => success (.string s) := by
  have first : run δ (fromCharCode r args) = charCodes δ r JSString.empty args :=
    charCodes_loop JSString.empty args
  simp only [stringStatic,Bind.bind,pure,run_bind,first,run_done]

theorem run_fromCodePoint (args : List Value) :
    run δ (stringStatic r .fromCodePoint args) =
      followed (codePoints δ r JSString.empty args) fun s => success (.string s) := by
  have first : run δ (fromCodePoint r args) = codePoints δ r JSString.empty args :=
    codePoints_loop JSString.empty args
  simp only [stringStatic,Bind.bind,pure,run_bind,first,run_done]

/-- On reaching an unrepresentable prefix no later coercion can throw
in lieu of the missing String, even if the next argument is a Symbol. -/
theorem no_suffix {s : JSString} (full : s.val.length = 2^53-1) (rest : List Value)
    (r : Realm) (δ : Dispatch) :
    run δ (fromCharCode.loop r s.val.reverse s.val.length (.undefined::rest)) = unavailable := by
  rw [charCodes_loop,charCodes]
  change followed (success (.finite 0 : Extended)) _ = _
  rw [followed_success,oversized (by simp only [List.length_append,List.length_singleton,full];decide)]
  funext h f out
  apply propext
  exact iff_false_intro (fun
    | .inl ⟨_,_,bad,_⟩ => bad.elim
    | .inr ⟨_,bad,_⟩ => bad.elim)

end Ecma262.Runtime.StringAudit
