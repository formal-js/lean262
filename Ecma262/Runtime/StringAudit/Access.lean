module

public import Ecma262.Runtime.StringAudit.Search
public import Ecma262.Runtime.StringAudit.WellFormed

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringAudit
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str rendered concat_value prefix_render)
open CallAudit (followed_assoc)
open StringFn (position interval singleton)

set_option maxRecDepth 8192
set_option maxHeartbeats 1550000

variable {δ : Dispatch} {r : Realm} {recv arg stop : Value}

theorem position_iff (s : JSString) (k : Extended) (i : Fin s.val.length) :
    position s k = some i ↔ k = .finite (i.val : Int) := by
  cases k with
  | inf => simp [position]
  | finite z =>
    simp only [position,Extended.finite.injEq]
    split
    · simp only [reduceCtorEq,false_iff]; omega
    split
    · simp only [Option.some.injEq,Fin.ext_iff]; omega
    · simp only [reduceCtorEq,false_iff]; omega

/-- Relative indexing is used only by at. The other three operations
share their conversion but differ on both invalid and valid offsets. -/
def indexed (δ : Dispatch) (r : Realm) (recv arg : Value) (relative : Bool)
    (missing : Value) (someValue : (s : JSString) → Fin s.val.length → Value) :=
  followed (text δ r recv) fun s =>
  followed (coercion δ (if relative then toAbsoluteIndex r.options arg s.val.length
      else toIntegerOrInfinity r.options arg)) fun k =>
  success (match position s k with
    | none => missing
    | some i => someValue s i)

def unit (s : JSString) (i : Fin s.val.length) : Value := .string (singleton s.val[i.val])
def unitCode (s : JSString) (i : Fin s.val.length) : Value :=
  .number (Number.ofInt s.val[i.val].val)
def pointCode (s : JSString) (i : Fin s.val.length) : Value :=
  .number (Number.ofInt (UTF16.codePointAt s i).point.val)

theorem run_at : run δ (StringFn.atIndex r recv arg) =
    indexed δ r recv arg true .undefined unit := by
  simp only [StringFn.atIndex,indexed,Bind.bind,pure,run_bind,run_text,run_coercion,ite_true]
  apply congrArg (followed _)
  funext s
  apply congrArg (followed _)
  funext k
  cases position s k <;> exact run_done _

theorem run_charAt : run δ (StringFn.charAt r recv arg) =
    indexed δ r recv arg false (.string JSString.empty) unit := by
  simp only [StringFn.charAt,indexed,Bind.bind,pure,run_bind,run_text,run_coercion,
    Bool.false_eq_true,ite_false]
  apply congrArg (followed _)
  funext s
  apply congrArg (followed _)
  funext k
  cases position s k <;> exact run_done _

theorem run_charCodeAt : run δ (StringFn.charCodeAt r recv arg) =
    indexed δ r recv arg false (.number .nan) unitCode := by
  simp only [StringFn.charCodeAt,indexed,Bind.bind,pure,run_bind,run_text,run_coercion,
    Bool.false_eq_true,ite_false]
  apply congrArg (followed _)
  funext s
  apply congrArg (followed _)
  funext k
  cases position s k <;> exact run_done _

theorem run_codePointAt : run δ (StringFn.codePointAt r recv arg) =
    indexed δ r recv arg false .undefined pointCode := by
  simp only [StringFn.codePointAt,indexed,Bind.bind,pure,run_bind,run_text,run_coercion,
    Bool.false_eq_true,ite_false]
  apply congrArg (followed _)
  funext s
  apply congrArg (followed _)
  funext k
  cases position s k <;> exact run_done _

def substringOffset (δ : Dispatch) (r : Realm) (v : Value) (len : Nat) (relative : Bool) :=
  if relative then coercion δ (toClampedIndex r.options v len) else offset δ r v len

def sectionOf (δ : Dispatch) (r : Realm) (recv arg stop : Value) (relative : Bool) :=
  followed (text δ r recv) fun s =>
  followed (substringOffset δ r arg s.val.length relative) fun i =>
  followed (if stop = .undefined then success s.val.length else
            substringOffset δ r stop s.val.length relative) fun j =>
  success (Value.string (if relative then interval s i j else interval s (min i j) (max i j)))

theorem interval_length (s : JSString) {i j : Nat} (bound : j ≤ s.val.length) :
    (interval s i j).val.length = j-i := by
  simp only [interval,List.length_take,List.length_drop]
  omega

theorem run_slice : run δ (StringFn.slice r recv arg stop) = sectionOf δ r recv arg stop true := by
  by_cases undef : stop = .undefined <;>
    simp only [undef,ite_true,ite_false,StringFn.slice,sectionOf,substringOffset,Bind.bind,pure,
      run_bind,run_text,run_coercion,run_done]

theorem run_substring : run δ (StringFn.substring r recv arg stop) =
    sectionOf δ r recv arg stop false := by
  by_cases undef : stop = .undefined <;>
    simp only [undef,ite_true,ite_false,StringFn.substring,sectionOf,substringOffset,Bind.bind,pure,
      run_bind,run_text,run_coercion,run_done,Bool.false_eq_true,StringFn.clamp,offset,followed_assoc,
      followed_success]


def concatenated (δ : Dispatch) (r : Realm) : JSString → List Value → Effect Value
  | s, [] => success (.string s)
  | s, arg :: args => followed (str δ r arg) fun next =>
    followed (concatenate (s.val ++ next.val)) fun result => concatenated δ r result args

private def loop (r : Realm) (initial : JSString) (args : List Value) : Program Value := do
  let mut result := initial
  for next in args do
    let s ← interpret (toJSString r.options next)
    result ← buildString (result.val ++ s.val)
  return .string result

private theorem run_loop (s : JSString) (args : List Value) :
    run δ (loop r s args) = concatenated δ r s args := by
  induction args generalizing s with
  | nil => simp only [loop,List.forIn_nil,concatenated,Bind.bind,pure,run_bind,run_done,followed_success]
  | cons arg args ih =>
    unfold loop
    simp only [List.forIn_cons,concatenated,Bind.bind,pure,Program.bind_assoc,run_bind,str,
      run_coercion,run_done,joined,followed_success]
    apply congrArg (followed _)
    funext next
    apply congrArg (followed _)
    funext result
    simpa only [loop,Bind.bind,pure,run_bind,run_done] using ih result

theorem run_concat (args : List Value) :
    run δ (StringFn.concat r recv args) =
      followed (text δ r recv) (fun s => concatenated δ r s args) := by
  change run δ (Program.bind (StringFn.coerce r recv) (fun s => loop r s args)) = _
  rw [run_bind,run_text]
  exact congrArg (followed _) (funext fun _ => run_loop _ _)

theorem literal_concat (s : JSString) (args : List JSString) :
    run δ (StringFn.concat r (.string s) (args.map Value.string)) =
      rendered (s.val ++ args.flatMap Subtype.val) := by
  rw [run_concat]
  change followed (followed (success ()) (fun _ => success s)) _ = _
  rw [followed_success,followed_success]
  induction args generalizing s with
  | nil =>
    simp only [List.map_nil,List.flatMap_nil,List.append_nil,concatenated,rendered,concat_value,
      followed_success]
  | cons a args ih =>
    rw [List.map_cons,List.flatMap_cons,concatenated]
    change followed (success a) _ = _
    simp only [followed_success,ih,prefix_render,List.append_assoc]

def trimmed (s : JSString) (side : StringFn.Trim) : Units :=
  let white := fun u : Unit16 => NumericText.white u.val
  let head := if side == .«end» then s.val else s.val.dropWhile white
  if side == .start then head else (head.reverse.dropWhile white).reverse

theorem trim_bound (s : JSString) (side : StringFn.Trim) :
    (trimmed s side).length ≤ s.val.length := by
  have drop (xs : Units) :
      (xs.dropWhile (fun u => NumericText.white u.val)).length ≤ xs.length :=
    by
      induction xs with
      | nil => exact Nat.le_refl _
      | cons x xs ih =>
        rw [List.dropWhile_cons]
        split
        · exact Nat.le.step ih
        · exact Nat.le_refl _
  unfold trimmed
  split
  · split
    · exact Nat.le_refl _
    · rw [List.length_reverse]
      exact Nat.le_trans (drop _) (by simp)
  · split
    · exact drop _
    · rw [List.length_reverse]
      exact Nat.le_trans (drop _) (by rw [List.length_reverse]; exact drop _)

theorem run_trim (side : StringFn.Trim) :
    run δ (StringFn.trimString r recv side) =
      followed (text δ r recv) (fun s => rendered (trimmed s side)) := by
  simp only [StringFn.trimString,trimmed,rendered,Bind.bind,pure,run_bind,run_done,run_text,joined]

def stringData : Value → Effect Value
  | .string s => success (.string s)
  | .object o => followed (objectSlot o) fun c =>
    match c.flavor with
    | .string s => success (.string s)
    | _ => ReferenceRecords.failure .typeError
  | _ => ReferenceRecords.failure .typeError

theorem run_this :
    run δ (do return Value.string (← thisStringValue recv)) = stringData recv := by
  cases recv <;> first | exact run_done _ | exact run_raise _ | skip
  simp only [thisStringValue,stringData,Bind.bind,pure,run_bind,run_read,followed_assoc]
  apply congrArg (followed _)
  funext c
  cases c.flavor <;> simp only [run_done,run_raise,followed_success,followed_failure]

theorem run_isWellFormed :
    run δ (StringFn.isWellFormed r recv) =
      followed (text δ r recv) (fun s => success (.boolean (UTF16.wellFormed s))) := by
  simp only [StringFn.isWellFormed,Bind.bind,pure,run_bind,run_text,run_done]

theorem run_toWellFormed :
    run δ (StringFn.toWellFormed r recv) =
      followed (text δ r recv) (fun s => success (.string (UTF16.toWellFormed s))) := by
  simp only [StringFn.toWellFormed,Bind.bind,pure,run_bind,run_text,run_done]

end Ecma262.Runtime.StringAudit
