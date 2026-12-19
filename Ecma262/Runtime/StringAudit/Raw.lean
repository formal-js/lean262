module

public import Ecma262.Runtime.RegExpReplaceAudit.Captures

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringAudit
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str)
open RegExpReplaceAudit (readKey readLength decimalKey run_decimal run_length length_bound)
open CallAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {δ : Dispatch} {literals : ObjectId} {subs : List Value}

def rawLiterals (δ : Dispatch) (r : Realm) (literals : ObjectId) (subs : List Value) :
    Nat → Nat → JSString → Effect JSString
  | _,0,result => success result
  | i,n+1,result =>
    followed (decimalKey i) fun k =>
    followed (readKey δ literals k) fun v =>
    followed (str δ r v) fun litText =>
    followed (concatenate (result.val ++ litText.val)) fun s =>
    if 0 < n then
      match subs[i]? with
      | some sub =>
        followed (str δ r sub) fun insert =>
        followed (concatenate (s.val ++ insert.val)) fun t =>
        rawLiterals δ r literals subs (i+1) n t
      | none => rawLiterals δ r literals subs (i+1) n s
    else success s

def rawTemplate (δ : Dispatch) (r : Realm) (template : Value) (subs : List Value) :=
  followed (objectFor r template) fun cooked =>
  followed (readKey δ cooked (key "raw")) fun value =>
  followed (objectFor r value) fun literals =>
  followed (readLength δ r literals lengthKey) fun count =>
  rawLiterals δ r literals subs 0 count JSString.empty

private def loopRaw (r : Realm) (literals : ObjectId) (subs : List Value)
    (initial : JSString) (i n : Nat) : Program JSString := do
  let mut result := initial
  for j in List.range' i n do
    let next ← get literals (← indexKey j)
    let s ← interpret (toJSString r.options next)
    result ← buildString (result.val ++ s.val)
    if j + 1 < i + n then
      if let some sub := subs[j]? then
        let subst ← interpret (toJSString r.options sub)
        result ← buildString (result.val ++ subst.val)
  return result

private theorem run_raw_loop (i n : Nat) (safe : i+n < 2^53) (initial : JSString) :
    run δ (loopRaw r literals subs initial i n) =
      rawLiterals δ r literals subs i n initial := by
  induction n generalizing i initial with
  | zero =>
    simp only [loopRaw,List.range'_zero,List.forIn_nil,rawLiterals,Bind.bind,pure,run_bind,
      run_done,followed_success]
  | succ n ih =>
    have key := run_decimal (δ := δ) (i := i) (by omega) r.options.roundUp
    unfold loopRaw
    simp only [List.range'_succ,List.forIn_cons,Bind.bind,pure,Program.bind_assoc,run_bind,
      key,Runtime.get,run_invoke,rawLiterals,readKey,run_coercion,str,joined]
    repeat' (apply congrArg (followed _); funext x)
    rename_i k v litText
    by_cases more : 0 < n
    · rw [ite_eq_left (show i+1 < i+(n+1) by omega),ite_eq_left more]
      cases subs[i]? with
      | none =>
        simp only [run_done,followed_success]
        simpa only [loopRaw,Bind.bind,pure,Runtime.get,run_bind,run_done,show i+1+n = i+(n+1) by omega] using
          ih (i+1) (by omega) x
      | some sub =>
        simp only [run_bind,run_done,followed_assoc,followed_success,run_coercion,joined]
        apply congrArg (followed _)
        funext insert
        apply congrArg (followed _)
        funext t
        simpa only [loopRaw,Bind.bind,pure,Runtime.get,run_bind,run_done,show i+1+n = i+(n+1) by omega] using
          ih (i+1) (by omega) t
    · have zero : n = 0 := by omega
      subst n
      simp only [pure,Nat.lt_irrefl,ite_false,List.range'_zero,List.forIn_nil,run_done,
        followed_success]

private theorem run_count (literals : ObjectId) :
    run δ (lengthOfArrayLike r literals) = readLength δ r literals lengthKey := run_length

private theorem valid_length {f g : Nat → Effect JSString}
    (eq : ∀ n, n < 2^53 → f n = g n) :
    followed (readLength δ r literals lengthKey) f =
      followed (readLength δ r literals lengthKey) g := by
  funext h last out
  apply propext
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨_,n,ok,ran⟩
    exact ⟨_,n,ok,(eq n (length_bound ok)) ▸ ran⟩
  · rintro ⟨_,n,ok,ran⟩
    exact ⟨_,n,ok,(eq n (length_bound ok)).symm ▸ ran⟩

theorem run_template (template : Value) :
    run δ (StringFn.raw r template subs) = rawTemplate δ r template subs := by
  unfold StringFn.raw rawTemplate
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Bind.bind,run_bind,run_object,Runtime.get,run_invoke,readKey]
  apply congrArg (followed _)
  funext cooked
  apply congrArg (followed _)
  funext v
  apply congrArg (followed _)
  funext literals
  rw [run_count]
  apply valid_length
  intro count safe
  split
  · subst count
    exact run_done _
  · simpa only [loopRaw,Bind.bind,Nat.zero_add,Runtime.get] using!
      (run_raw_loop (δ := δ) (r := r) (literals := literals) (subs := subs)
        0 count (by omega) JSString.empty)

theorem run_raw (args : List Value) :
    run δ (stringStatic r .raw args) =
      followed (rawTemplate δ r (argument args 0) args.tail) fun s => success (.string s) := by
  simp only [stringStatic,Bind.bind,pure,run_bind,run_template,run_done]

end Ecma262.Runtime.StringAudit
