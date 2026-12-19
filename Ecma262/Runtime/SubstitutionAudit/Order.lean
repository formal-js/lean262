module

public import Ecma262.Runtime.SubstitutionAudit.Replace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SubstitutionAudit
open ReferenceRecords OperatorsAudit
open CallAudit (followed_assoc)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {obj : ObjectId} {recv search replacement : Value}
    {all : Bool}

def require : Value → Effect Unit
  | .null | .undefined => ReferenceRecords.failure .typeError
  | _ => success ()

def str (δ : Dispatch) (r : Realm) (value : Value) :=
  coercion δ (toJSString r.options value)

def regexp (δ : Dispatch) (r : Realm) (obj : ObjectId) : Effect Bool :=
  followed (method δ obj (.get (.sym r.matchSymbol) (.object obj))) fun matcher =>
  if matcher ≠ .undefined then success (matcher.toBoolean r.options.web)
  else followed (objectSlot obj) fun cell => success cell.regExpMatcher

def global (δ : Dispatch) (r : Realm) (obj : ObjectId) : Effect Unit :=
  followed (regexp δ r obj) fun yes =>
  if yes then
    followed (method δ obj (.get (key "flags") (.object obj))) fun flags =>
    followed (require flags) fun _ =>
    followed (str δ r flags) fun text =>
    if text.val.contains 103 then success () else ReferenceRecords.failure .typeError
  else success ()

def getReplacer (δ : Dispatch) (r : Realm) (obj : ObjectId) : Effect (Option ObjectId) :=
  followed (method δ obj (.get (.sym r.replaceSymbol) (.object obj))) fun
    | .null | .undefined => success none
    | .object fn => followed (objectSlot fn) fun cell =>
      if cell.callable then success (some fn) else ReferenceRecords.failure .typeError
    | _ => ReferenceRecords.failure .typeError

theorem run_require (v : Value) :
    run δ (Program.fromResult v.requireObjectCoercible) = require v := by
  cases v <;> first | exact run_done _ | exact run_raise _

theorem run_regexp : run δ (isRegExp r (.object obj)) = regexp δ r obj := by
  simp only [isRegExp,regexp,Runtime.get,Bind.bind,pure,run_bind,run_invoke,run_if,run_done,run_read]

theorem run_global : run δ (StringFn.requireGlobal r obj) = global δ r obj := by
  simp only [StringFn.requireGlobal,global,Runtime.get,StringFn.coerce,Bind.bind,pure,run_bind,
    run_regexp,run_invoke,run_if,run_done,run_coercion,run_require,followed_assoc,str,run_raise]

theorem run_replacer :
    run δ (getMethod r (.object obj) (.sym r.replaceSymbol)) = getReplacer δ r obj := by
  simp only [getMethod,getV,Bind.bind,pure,run_bind,run_object,objectFor,followed_success,
    run_invoke,getReplacer]
  apply congrArg (followed _)
  funext v
  cases v <;> simp only [run_raise,run_done,run_bind,run_if,run_read]

/-- Receiver coercion, search coercion and the replacement decision
precede the no-match return. In particular a non-callable replacement
is coerced even when neither replacement algorithm finds a match. -/
def ordinary (δ : Dispatch) (r : Realm) (recv search replacement : Value) (all : Bool) :
    Effect Value :=
  followed (str δ r recv) fun s =>
  followed (str δ r search) fun needle =>
  followed (slot Cell.callable replacement) fun callback =>
  if callback then applyHits δ r s needle replacement none all
  else followed (str δ r replacement) fun template =>
    applyHits δ r s needle replacement (some template) all

private def fallback (r : Realm) (recv search replacement : Value) (all : Bool) : Program Value := do
  let s ← interpret (toJSString r.options recv)
  let needle ← interpret (toJSString r.options search)
  let template ← if ← isCallable replacement then pure none
    else do pure (some (← interpret (toJSString r.options replacement)))
  applyList r s needle replacement template all

private theorem run_fallback :
    run δ (fallback r recv search replacement all) = ordinary δ r recv search replacement all := by
  simp only [ordinary,fallback,str,Bind.bind,pure,run_bind,run_coercion,run_callable,run_if,
    run_done,followed_success,run_list]

def lookup (δ : Dispatch) (r : Realm) (recv replacement : Value) (all : Bool)
    (obj : ObjectId) : Effect Value :=
  followed (getReplacer δ r obj) fun
    | some fn => dispatchCall δ (.object fn) (.object obj) [recv,replacement]
    | none => ordinary δ r recv (.object obj) replacement all

private def dispatch (r : Realm) (recv replacement : Value) (all : Bool)
    (obj : ObjectId) : Program Value := do
  if let some f ← getMethod r (.object obj) (.sym r.replaceSymbol) then
    return ← call (.object f) (.object obj) [recv,replacement]
  fallback r recv (.object obj) replacement all

private theorem run_dispatch :
    run δ (dispatch r recv replacement all obj) = lookup δ r recv replacement all obj := by
  simp only [dispatch,lookup,Bind.bind,run_bind,run_replacer]
  apply congrArg (followed _)
  funext fn
  cases fn
  · exact run_fallback
  · exact run_call _ _ _

/-- The IsRegExp and flags checks are exclusive to replaceAll on an
Object. A present @@replace receives the original values. Its return
completion bypasses every ordinary coercion and replacement step. -/
def algorithm (δ : Dispatch) (r : Realm) (recv search replacement : Value) (all : Bool) :
    Effect Value :=
  followed (require recv) fun _ =>
  match search with
  | .object obj =>
    if all then followed (global δ r obj) fun _ => lookup δ r recv replacement all obj
    else lookup δ r recv replacement all obj
  | _ => ordinary δ r recv search replacement all

theorem run_replace :
    run δ (StringFn.replace r recv search replacement all) =
      algorithm δ r recv search replacement all := by
  unfold StringFn.replace algorithm
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,run_bind,run_require]
  apply congrArg (followed _)
  funext _
  cases search <;> try exact run_fallback
  cases all
  · exact run_dispatch
  · exact (run_bind _ _).trans (by rw [run_global]; exact congrArg (followed _) (funext fun _ => run_dispatch))

theorem method_replace (args : List Value) :
    run δ (stringMethod r .replace recv args) =
      algorithm δ r recv (argument args 0) (argument args 1) false := run_replace

theorem method_all (args : List Value) :
    run δ (stringMethod r .replaceAll recv args) =
      algorithm δ r recv (argument args 0) (argument args 1) true := run_replace

end Ecma262.Runtime.SubstitutionAudit
