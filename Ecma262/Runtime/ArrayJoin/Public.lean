module

public import Ecma262.Runtime.ArrayJoin.Trace

@[expose] public section

namespace Ecma262.Runtime.ArrayJoin
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str concat_value)

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {sep initial : JSString}
  {name : Option Key} {args : List Value} {i n : Nat} {h mid final : Heap}
  {v recv : Value} {err : Abrupt}

open Flatten
open RegExpReplaceAudit (readKey)
variable {separator : Value} {base : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy}

def delimiter (δ : Dispatch) (r : Realm) (v : Value) :=
  if v = .undefined then success (lit ",") else str δ r v

def result (δ : Dispatch) (r : Realm) (o : ObjectId) (n : Nat) (sep : JSString)
    (name : Option Key) : Effect Value :=
  followed (walk (visit δ r o name []) sep 0 n JSString.empty) fun s => success (.string s)

/-- The separator conversion follows the length snapshot even for
a zero-length receiver, and can affect subsequent property lookups. -/
def join (δ : Dispatch) (r : Realm) (recv separator : Value) :=
  followed (ArrayPublic.receiver δ r recv) fun (o,n) =>
  followed (delimiter δ r separator) fun sep => result δ r o n sep none

/-- ECMA-262 without ECMA-402 uses the realm's implementation-defined
separator and passes no arguments to each element's method. -/
def locale (δ : Dispatch) (r : Realm) (recv : Value) :=
  followed (ArrayPublic.receiver δ r recv) fun (o,n) =>
    result δ r o n r.localizedListSeparator (some (key "toLocaleString"))

/-- The join getter runs on the boxed receiver. The callability check
uses the heap after that Get. A non-callable value selects the intrinsic
Object.prototype.toString, with no lookup of an overridable property. -/
def display (δ : Dispatch) (r : Realm) (recv : Value) :=
  followed (objectFor r recv) fun o =>
  followed (readKey δ o (key "join")) fun fn =>
  followed (slot Cell.callable fn) fun ok =>
    dispatchCall δ (if ok then fn else .object r.objectToString) (.object o) []

theorem run_join : run δ (ArrayFn.join r recv separator) = join δ r recv separator := by
  simp only [ArrayFn.join,join,result,Bind.bind,pure,run_bind,ArrayPublic.run_receiver]
  apply congrArg (followed _)
  funext pair
  by_cases eq : separator = .undefined <;>
    simp only [eq,ite_true,ite_false,run_coercion,str,run_done,run_bind,run_indexed,delimiter]

theorem run_locale : run δ (ArrayFn.toLocaleString r recv) = locale δ r recv := by
  simp only [ArrayFn.toLocaleString,locale,result,Bind.bind,pure,run_bind,ArrayPublic.run_receiver]
  apply congrArg (followed _)
  funext pair
  simp only [run_done,run_indexed]

theorem run_display : run δ (arrayToString r recv) = display δ r recv := by
  simp only [arrayToString,display,Bind.bind,Runtime.get,readKey,run_bind,run_object,
    run_invoke,run_callable,run_call]

local notation "dispatch" => ecmaDispatch base opts host policy

theorem public_join (installed : Installed r h) (recv : Value) (args : List Value) :
    ∃ fn, Link r h (lit "join") 1 (.array .join) fn ∧
      ∀ z out, Runs dispatch h (publicCall r (lit "join") recv args) z out ↔
        ArrayPublic.observe r fn (join dispatch r recv (argument args 0)) h z out :=
  ArrayPublic.all_methods installed (by decide) run_join

theorem public_locale (installed : Installed r h) (recv : Value) (args : List Value) :
    ∃ fn, Link r h (lit "toLocaleString") 0 (.array .toLocaleString) fn ∧
      ∀ z out, Runs dispatch h (publicCall r (lit "toLocaleString") recv args) z out ↔
        ArrayPublic.observe r fn (locale dispatch r recv) h z out :=
  ArrayPublic.all_methods installed (by decide) run_locale

theorem public_display (installed : Installed r h) (recv : Value) (args : List Value) :
    ∃ fn, Link r h (lit "toString") 0 .arrayToString fn ∧
      ∀ z out, Runs dispatch h (publicCall r (lit "toString") recv args) z out ↔
        ArrayPublic.observe r fn (display dispatch r recv) h z out := by
  obtain ⟨fn,link⟩ := installed.methods (lit "toString") 0 .arrayToString
    (List.mem_append.mpr (.inr (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  exact ⟨_,link,fun _ _ => ArrayPublic.observed installed link run_display⟩

end Ecma262.Runtime.ArrayJoin
