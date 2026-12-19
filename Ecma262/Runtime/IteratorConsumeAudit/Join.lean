module

public import Ecma262.Runtime.IteratorConsumeAudit.Includes
public import Ecma262.Runtime.ArrayJoin.Trace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorConsumeAudit
open ReferenceRecords
open ArgumentAudit (run_take stepValue)
open ForOfAudit (fromObject run_direct)
open ObjectGrouping (collect run_collect run_guard)
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str)
open ArrayFrom (guarded guarded_error guarded_ok)
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {δ : Dispatch} {r : Realm} {h f : Heap} {it : IteratorRecord}
    {recv sep v : Value} {delimiter : JSString} {obj : ObjectId} {e : Abrupt}

/-- The pending throw is exposed before the iterator's return lookup.
This is used both before acquiring next and inside the loop. -/
theorem conversion_error :
    guarded δ r it (str δ r v) h f (.error e) ↔
    ∃ failed raw prepared reason reply, str δ r v h failed (.error raw) ∧
      CollectionAbrupt.Published r failed raw prepared reason ∧
      DestructuringAudit.cleanup δ it prepared f reply ∧
      (.error e : Outcome JSString) = IteratorRecord.closeDecision (.error reason) reply := by
  rw [guarded_error]
  rw [←IteratorVisitAudit.run_cleanup (r := r)]
  constructor
  · rintro ⟨_,_,_,_,act,pub,_,clean,eq⟩; exact ⟨_,_,_,_,_,act,pub,clean,eq⟩
  · rintro ⟨_,_,_,_,_,act,pub,clean,eq⟩; exact ⟨_,_,_,_,act,pub,_,clean,eq⟩

def separator (δ : Dispatch) (r : Realm) (obj : ObjectId) (sep : Value) : Effect JSString :=
  if sep = .undefined then success (lit ",")
  else guarded δ r (IteratorFn.initial obj) (str δ r sep)

def field (δ : Dispatch) (r : Realm) (it : IteratorRecord) (v : Value) : Effect JSString :=
  if v = .undefined ∨ v = .null then success JSString.empty
  else guarded δ r it (str δ r v)

def before (sep : JSString) (first : Bool) : Units := if first then [] else sep.val

def turnJoin (δ : Dispatch) (r : Realm) (it : IteratorRecord) (sep : JSString)
    (state : JSString × Bool) : Effect ((JSString × Bool) ⊕ Value) :=
  followed (stepValue δ r it) fun
  | none => success (.inr (.string state.1))
  | some v =>
    followed (concatenate (state.1.val ++ before sep state.2)) fun front =>
    followed (field δ r it v) fun text =>
    followed (concatenate (front.val ++ text.val)) fun acc => success (.inl (acc,false))

private def joinBody (r : Realm) (it : IteratorRecord) (sep : JSString)
    (state : JSString × Bool) : Program ((JSString × Bool) ⊕ Value) := do
  let (result,first) := state
  let some v ← it.takeValue r | return .inr (.string result)
  let part ← if first then pure result else buildString (result.val ++ sep.val)
  if v = .undefined ∨ v = .null then return .inl (part,false)
  let s ← it.onAbrupt r (interpret (toJSString r.options v))
  return .inl (← buildString (part.val ++ s.val),false)

theorem unchanged (s : JSString) : concatenate (s.val ++ []) = success s := by
  funext h f out
  apply propext
  rw [List.append_nil]
  constructor
  · rintro ⟨rfl,t,eq,rfl⟩
    exact ⟨rfl,congrArg Except.ok (Subtype.ext eq)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,_,rfl,rfl⟩

private theorem turn_join (state : JSString × Bool) :
    run δ (joinBody r it delimiter state) = turnJoin δ r it delimiter state := by
  rcases state with ⟨acc,first⟩
  simp only [joinBody,turnJoin,Bind.bind,run_bind,run_take]
  apply congrArg (followed _)
  funext item
  cases item with
  | none => exact run_done _
  | some x =>
    cases first <;> by_cases skip : x = .undefined ∨ x = .null <;>
      simp only [before,Bool.false_eq_true,skip,ite_false,ite_true,field,run_bind,run_guard,
        OperatorsAudit.run_coercion,str,joined,pure,run_done,followed_success,JSString.empty,unchanged]

def join (δ : Dispatch) (r : Realm) (recv sep : Value) : Effect Value :=
  match recv with
  | .object obj => followed (separator δ r obj sep) fun s =>
    followed (fromObject δ obj) fun it =>
    collect (turnJoin δ r it s) (JSString.empty,true)
  | _ => ReferenceRecords.failure .typeError

theorem run_join : run δ (IteratorFn.join r recv sep) = join δ r recv sep := by
  cases recv <;> first | exact run_raise _ | skip
  rename_i o
  have step (d : JSString) (it : IteratorRecord) := run_collect (JSString.empty,true) (turn_join (δ := δ) (r := r) (it := it) (delimiter := d))
  by_cases skip : sep = .undefined <;> simp only [IteratorFn.join,requireObject,Bind.bind,
    join,separator,skip,ite_true,ite_false,run_bind,run_direct,run_guard,str,
    OperatorsAudit.run_coercion,pure,run_done,followed_success]
  · apply congrArg (followed _); funext it; exact step _ it
  · apply congrArg (followed _); funext d
    apply congrArg (followed _); funext it; exact step _ it

end Ecma262.Runtime.IteratorConsumeAudit
