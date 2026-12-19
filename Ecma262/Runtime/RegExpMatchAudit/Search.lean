module

public import Ecma262.Runtime.RegExpMatchAudit.Match

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAudit
open ReferenceRecords OperatorsAudit RegExpReplaceAudit
open SubstitutionAudit (str)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {obj : ObjectId} {s : JSString}
  {recv arg old now v : Value} {h f : Heap} {err : Abrupt}

/-- Strict Set with the original receiver. A proxy may return false
with observable effects even in the absence of a thrown completion. -/
def assign (δ : Dispatch) (obj : ObjectId) (v : Value) : Effect Unit :=
  followed (method δ obj (.set (key "lastIndex") v (.object obj))) fun accepted =>
    if accepted then success () else ReferenceRecords.failure .typeError

theorem run_assign : run δ (set obj (key "lastIndex") v true) = assign δ obj v := by
  simp only [set,Bind.bind,run_bind,run_invoke,assign]
  apply congrArg (followed _)
  funext b
  cases b
  · exact run_raise _
  · exact run_done _

theorem assign_error :
    assign δ obj v h f (.error err) ↔
      method δ obj (.set (key "lastIndex") v (.object obj)) h f (.error err) ∨
      (method δ obj (.set (key "lastIndex") v (.object obj)) h f (.ok false) ∧
        err = .fault .typeError) := by
  rw [assign,followed_error]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,_|_,set,hf,eq⟩
    · subst f; exact ⟨set,Except.error.inj eq⟩
    · contradiction
  · rintro ⟨ran,rfl⟩
    exact ⟨_,false,ran,rfl,rfl⟩

/-- Equality here is SameValue, with NaN equal to itself, distinct
signed zeroes and no numeric coercion of strings or objects. -/
def adjust (δ : Dispatch) (obj : ObjectId) (now target : Value) : Effect Unit :=
  if now = target then success () else assign δ obj target

theorem adjust_same (v : Value) : adjust δ obj v v = success () := ite_eq_left rfl

def report (δ : Dispatch) : Option ObjectId → Effect Value
  | none => success (.number Number.one.unaryMinus)
  | some result => readKey δ result (key "index")

def probe (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString)
    (old : Value) : Effect Value :=
  followed (adjust δ obj old (.number .zero)) fun _ =>
  followed (execute δ r obj s) fun result =>
  followed (readKey δ obj (key "lastIndex")) fun now =>
  followed (adjust δ obj now old) fun _ =>
  report δ result

def searchEffect (δ : Dispatch) (r : Realm) (recv arg : Value) : Effect Value :=
  match recv with
  | .object obj =>
    followed (str δ r arg) fun s =>
    followed (readKey δ obj (key "lastIndex")) (probe δ r obj s)
  | _ => ReferenceRecords.failure .typeError

theorem run_search : run δ (regExpSearch r recv arg) = searchEffect δ r recv arg := by
  cases recv <;> simp only [regExpSearch,requireObject,searchEffect,Bind.bind,run_bind,
    run_raise,followed_failure,run_done,followed_success,RegExpSymbolFn.string,run_coercion,
    str,Runtime.get,run_invoke,readKey]
  rename_i obj
  apply congrArg (followed _)
  funext s
  apply congrArg (followed _)
  funext old
  simp only [probe,adjust,readKey,run_bind,run_invoke,run_execute,run_if,run_assign,pure,Value.sameValue,
    decide_eq_true_eq]
  by_cases eq : old = .number .zero <;>
    simp only [eq,not_true_eq_false,ne_eq,ite_false,ite_true,not_false_eq_true,followed_success]
  all_goals
    repeat' (apply congrArg (followed _); funext x)
    split <;> try rw [followed_success]
    all_goals
      repeat' (apply congrArg (followed _); funext x)
      cases ‹Option ObjectId› <;> first | rfl | exact run_done _ | exact run_invoke _ _

/-- All successful paths through search. Even the null result requires
the post-execution Get and any restoration before returning -1. -/
theorem probe_ok :
    probe δ r obj s old h f (.ok v) ↔
      ∃ a b c d result current,
        adjust δ obj old (.number .zero) h a (.ok ()) ∧
        execute δ r obj s a b (.ok result) ∧
        readKey δ obj (key "lastIndex") b c (.ok current) ∧
        adjust δ obj current old c d (.ok ()) ∧
        report δ result d f (.ok v) := by
  simp only [probe,followed_ok]
  constructor
  · rintro ⟨_,_,reset,_,_,exec,_,_,read,_,_,restore,answer⟩
    exact ⟨_,_,_,_,_,_,reset,exec,read,restore,answer⟩
  · rintro ⟨_,_,_,_,_,_,reset,exec,read,restore,answer⟩
    exact ⟨_,_,reset,_,_,exec,_,_,read,_,_,restore,answer⟩

/-- A failed exec is not subject to a finally clause. Conversely a
throw from the result's index accessor can only occur after restoration. -/
theorem probe_error :
    probe δ r obj s old h f (.error err) ↔
      adjust δ obj old (.number .zero) h f (.error err) ∨
      ∃ a, adjust δ obj old (.number .zero) h a (.ok ()) ∧
        (execute δ r obj s a f (.error err) ∨
        ∃ b result, execute δ r obj s a b (.ok result) ∧
          (readKey δ obj (key "lastIndex") b f (.error err) ∨
          ∃ c current, readKey δ obj (key "lastIndex") b c (.ok current) ∧
            (adjust δ obj current old c f (.error err) ∨
            ∃ d matched, adjust δ obj current old c d (.ok ()) ∧
              result = some matched ∧ readKey δ matched (key "index") d f (.error err)))) := by
  have aux {d} {result : Option ObjectId} :
      report δ result d f (.error err) ↔
        ∃ matched, result = some matched ∧
          readKey δ matched (key "index") d f (.error err) := by
    cases result <;> simp [report,success]
  have uniq (p : Unit → Prop) : (∃ x, p x) ↔ p () :=
    ⟨fun ⟨_,proof⟩ => proof, fun proof => ⟨_,proof⟩⟩
  simp [probe,followed_error,aux,uniq]

end Ecma262.Runtime.RegExpMatchAudit
