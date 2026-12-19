module

public import Ecma262.Runtime.RegExpReplaceAudit
public import Ecma262.Runtime.DestructuringAudit.Fresh

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAudit
open ReferenceRecords OperatorsAudit RegExpReplaceAudit
open DestructuringAudit (appendValue run_define)
open RegExpSymbolFn (fullUnicode)
open SubstitutionAudit (str)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {obj array : ObjectId} {s : JSString}
  {unicode : Bool} {recv arg : Value} {count : Nat}

/-- The normal end of global collection distinguishes the empty result
from an array of empty strings by the mathematical count, not by lastIndex. -/
def answer (array : ObjectId) (count : Nat) : Value :=
  if count = 0 then .null else .object array

def step (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString)
    (unicode : Bool) (array : ObjectId) (count : Nat) : Effect (Nat ⊕ Value) :=
  followed (execute δ r obj s) fun
  | none => success (.inr (answer array count))
  | some result =>
    followed (matchText δ r result) fun text =>
    followed (appendValue δ array count (.string text)) fun _ =>
    followed (advanceIfEmpty δ r obj s unicode text) fun _ =>
    success (.inl (count + 1))

private def iteration (r : Realm) (obj : ObjectId) (s : JSString) (unicode : Bool)
    (array : ObjectId) (count : Nat) : Program (Nat ⊕ Value) := do
  let some result ← regExpExec r obj s | return .inr (answer array count)
  let text ← RegExpSymbolFn.matchedString r result
  RegExpSymbolFn.append array count (.string text)
  RegExpSymbolFn.advanceEmpty r obj s unicode text
  return .inl (count + 1)

private theorem run_iteration :
    run δ (iteration r obj s unicode array count) = step δ r obj s unicode array count := by
  simp only [iteration,step,Bind.bind,run_bind,run_execute]
  apply congrArg (followed _)
  funext result
  cases result
  · exact run_done _
  · simp only [RegExpSymbolFn.append,Bind.bind,appendValue,run_bind,run_define,
      run_matchText,run_advance,pure,run_done]

def emptyArray (r : Realm) : Effect ObjectId :=
  fun h f out => ∃ a, h.objects a = none ∧
    f = h.set a (ArrayInstances.initial r 0) ∧ out = .ok a

theorem run_emptyArray : run δ (arrayCreate r 0) = emptyArray r := by
  funext h f out
  exact propext (ArrayInstances.create_iff.trans (by rw [ite_eq_left (by decide)]; rfl))

/-- The flags used here are the public string read once before the reset.
The intrinsic path of each RegExpExec still uses its own internal flags. -/
def collect (δ : Dispatch) (r : Realm) (obj : ObjectId) (s flags : JSString) : Effect Value :=
  if flags.val.contains 103 then
    followed (writeIndex δ obj .zero) fun _ =>
    followed (emptyArray r) fun array =>
    Loop (step δ r obj s (fullUnicode flags) array) 0
  else followed (execute δ r obj s) fun result => success (protoValue result)

def matchEffect (δ : Dispatch) (r : Realm) (recv arg : Value) : Effect Value :=
  match recv with
  | .object obj =>
    followed (str δ r arg) fun s =>
    followed (readFlags δ r obj) (collect δ r obj s)
  | _ => ReferenceRecords.failure .typeError

theorem run_match : run δ (regExpMatch r recv arg) = matchEffect δ r recv arg := by
  cases recv <;> simp only [regExpMatch,requireObject,matchEffect,Bind.bind,run_bind,
    run_raise,followed_failure,run_done,followed_success,RegExpSymbolFn.string,run_coercion,
    str,run_flags]
  rename_i obj
  apply congrArg (followed _)
  funext s
  apply congrArg (followed _)
  funext flags
  rw [collect]
  cases flags.val.contains 103
  · simp only [ite_eq_right,Bool.false_eq_true,not_false_eq_true,
      run_bind,run_execute,pure,run_done]
  · change run δ (Program.bind (set obj (key "lastIndex") (.number .zero) true)
      fun _ => Program.bind (arrayCreate r 0) fun array =>
        Program.repeatFrom 0 (iteration r obj s (fullUnicode flags) array)) = _
    simp only [run_bind,RegExpReplaceAudit.run_write,run_emptyArray,run_loop,run_iteration,ite_eq_left]

end Ecma262.Runtime.RegExpMatchAudit
