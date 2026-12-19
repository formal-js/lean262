module

public import Ecma262.Runtime.SubstitutionAudit
public import Ecma262.Runtime.RegExp

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringAudit
open ReferenceRecords OperatorsAudit
open SubstitutionAudit (str require global run_require run_global)
open CallAudit (followed_assoc)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {obj fn : ObjectId} {recv arg limit : Value}
    {op : StringPatternMethod} {sym : SymbolId} {h mid start f : Heap} {out : Outcome Value}

/-- GetMethod, specialized to the original object as receiver. A property
getter can run arbitrary code. Only null and undefined request fallback. -/
def hook (δ : Dispatch) (o : ObjectId) (sym : SymbolId) : Effect (Option ObjectId) :=
  followed (method δ o (.get (.sym sym) (.object o))) fun
    | .null | .undefined => success none
    | .object fn => followed (objectSlot fn) fun cell =>
      if cell.callable then success (some fn) else ReferenceRecords.failure .typeError
    | _ => ReferenceRecords.failure .typeError

theorem run_hook :
    run δ (getMethod r (.object obj) (.sym sym)) = hook δ obj sym := by
  simp only [getMethod,getV,Bind.bind,pure,run_bind,run_object,objectFor,followed_success,
    run_invoke,hook]
  apply congrArg (followed _)
  funext v
  cases v <;> simp only [run_raise,run_done,run_bind,run_if,run_read]

def symbol (r : Realm) : StringPatternMethod → SymbolId
  | .matchOne => r.matchSymbol
  | .matchAll => r.matchAllSymbol
  | .search => r.searchSymbol

def flags (op : StringPatternMethod) : Value :=
  if op == .matchAll then .string (lit "g") else .undefined

/-- RegExpCreate is unconditional on the fallback path. Allocation
precedes conversion of the pattern. Invoke then does an observable Get
on that fresh object and calls the result with the coerced string. -/
def ordinaryPattern (δ : Dispatch) (r : Realm) (op : StringPatternMethod)
    (recv arg : Value) : Effect Value :=
  followed (str δ r recv) fun s =>
  followed (run δ (regExpAlloc r r.regExpConstructor)) fun fresh =>
  followed (run δ (regExpInitialize r fresh arg (flags op))) fun obj =>
  followed (method δ obj (.get (.sym (symbol r op)) (.object obj))) fun fn =>
  dispatchCall δ fn (.object obj) [.string s]

private def ordinaryProgram (r : Realm) (op : StringPatternMethod) (recv arg : Value) :
    Program Value := do
  let s ← interpret (toJSString r.options recv)
  let rx ← regExpCreate r arg (flags op)
  invokeValue r (.object rx) (.sym (symbol r op)) [.string s]

private theorem run_ordinary :
    run δ (ordinaryProgram r op recv arg) = ordinaryPattern δ r op recv arg := by
  simp only [ordinaryProgram,ordinaryPattern,str,regExpCreate,invokeValue,getV,Bind.bind,
    run_bind,run_coercion,run_object,objectFor,followed_success,run_invoke,followed_assoc,run_call]

def patternLookup (δ : Dispatch) (r : Realm) (op : StringPatternMethod)
    (recv : Value) (obj : ObjectId) : Effect Value :=
  followed (hook δ obj (symbol r op)) fun
    | some fn => dispatchCall δ (.object fn) (.object obj) [recv]
    | none => ordinaryPattern δ r op recv (.object obj)

private def lookupProgram (r : Realm) (op : StringPatternMethod)
    (recv : Value) (obj : ObjectId) : Program Value := do
  if let some fn ← getMethod r (.object obj) (.sym (symbol r op)) then
    return ← call (.object fn) (.object obj) [recv]
  ordinaryProgram r op recv (.object obj)

private theorem run_lookup :
    run δ (lookupProgram r op recv obj) = patternLookup δ r op recv obj := by
  simp only [lookupProgram,patternLookup,Bind.bind,run_bind,run_hook]
  apply congrArg (followed _)
  funext fn
  cases fn
  · exact run_ordinary
  · exact run_call _ _ _

def pattern (δ : Dispatch) (r : Realm) (op : StringPatternMethod)
    (recv arg : Value) : Effect Value :=
  followed (require recv) fun _ =>
  match arg with
  | .object o =>
    if op == .matchAll then followed (global δ r o) fun _ => patternLookup δ r op recv o
    else patternLookup δ r op recv o
  | _ => ordinaryPattern δ r op recv arg

/-- The sole global-flag check here is matchAll with an object argument.
The custom method sees the uncoerced receiver and may return any value. -/
theorem run_pattern : run δ (stringPattern r op recv arg) = pattern δ r op recv arg := by
  unfold stringPattern pattern
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,run_bind,run_require]
  apply congrArg (followed _)
  funext _
  cases arg <;> try exact run_ordinary
  rename_i o
  cases op
  · exact run_lookup (op := .matchOne) (r := r) (obj := o) (recv := recv)
  · change run δ (Program.bind (StringFn.requireGlobal r o) (fun _ => lookupProgram r .matchAll recv o)) =
      followed (global δ r o) (fun _ => patternLookup δ r .matchAll recv o)
    rw [run_bind,run_global]
    exact congrArg (followed _) (funext fun _ => run_lookup)
  · exact run_lookup (op := .search) (r := r) (obj := o) (recv := recv)

theorem customPattern
    (valid : require recv h h (.ok ()))
    (guarded : if op == .matchAll then global δ r obj h mid (.ok ()) else mid = h)
    (found : hook δ obj (symbol r op) mid start (.ok (some fn)))
    (called : dispatchCall δ (.object fn) (.object obj) [recv] start f out) :
    Runs δ h (stringPattern r op recv (.object obj)) f out := by
  change run δ _ h f out
  rw [run_pattern,pattern]
  have ok : patternLookup δ r op recv obj mid f out := .inl ⟨_,some fn,found,called⟩
  refine .inl ⟨h,(),valid,?_⟩
  split
  · exact .inl ⟨mid,(),by simpa only [ite_eq_left (by assumption)] using guarded,ok⟩
  · rename_i no
    rw [ite_eq_right no] at guarded
    subst mid
    exact ok

theorem flags_abort {err : Abrupt} (valid : require recv h h (.ok ()))
    (bad : global δ r obj h f (.error err)) :
    Runs δ h (stringPattern r .matchAll recv (.object obj)) f (.error err) := by
  change run δ _ h f _
  rw [run_pattern,pattern]
  exact .inl ⟨h,(),valid,.inr ⟨_,bad,rfl⟩⟩


def splitLimit (δ : Dispatch) (r : Realm) (v : Value) : Effect Nat :=
  if v = .undefined then success (2^32-1)
  else followed (coercion δ (toUint32 r.options v)) fun n => success n.toUint32

def splitItems (s sep : JSString) (arg : Value) (n : Nat) :=
  if n = 0 then [] else if arg = .undefined then [s] else StringFn.splitText s sep n

def array (δ : Dispatch) (r : Realm) (xs : List JSString) : Effect Value :=
  followed (run δ (createArrayFromList r (xs.map Value.string))) fun a => success (.object a)

def ordinarySplit (δ : Dispatch) (r : Realm) (recv arg limit : Value) : Effect Value :=
  followed (str δ r recv) fun s =>
  followed (splitLimit δ r limit) fun n =>
  followed (str δ r arg) fun sep =>
  array δ r (splitItems s sep arg n)

private def splitProgram (r : Realm) (recv arg limit : Value) : Program Value := do
  let s ← interpret (toJSString r.options recv)
  let n ← if limit = .undefined then pure (2^32-1 : Nat)
          else do pure (← interpret (toUint32 r.options limit)).toUint32
  let sep ← interpret (toJSString r.options arg)
  return .object (← createArrayFromList r ((splitItems s sep arg n).map Value.string))

private theorem run_ordinarySplit :
    run δ (splitProgram r recv arg limit) = ordinarySplit δ r recv arg limit := by
  by_cases q : limit = .undefined <;>
    simp only [q,ite_true,ite_false,followed_assoc,ordinarySplit,splitProgram,splitLimit,str,array,
      Bind.bind,pure,run_bind,run_done,run_coercion]

def splitLookup (δ : Dispatch) (r : Realm) (recv limit : Value) (obj : ObjectId) : Effect Value :=
  followed (hook δ obj r.splitSymbol) fun
    | some f => dispatchCall δ (.object f) (.object obj) [recv,limit]
    | none => ordinarySplit δ r recv (.object obj) limit

def split (δ : Dispatch) (r : Realm) (recv arg limit : Value) : Effect Value :=
  followed (require recv) fun _ =>
  match arg with
  | .object obj => splitLookup δ r recv limit obj
  | _ => ordinarySplit δ r recv arg limit

/-- Even a limit converted to zero cannot elide ToString(separator).
A present splitter receives the original receiver and unconverted limit. -/
theorem run_split : run δ (StringFn.split r recv arg limit) = split δ r recv arg limit := by
  unfold StringFn.split split
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,run_bind,run_require]
  apply congrArg (followed _)
  funext _
  cases arg <;> try exact run_ordinarySplit
  rename_i obj
  change run δ (Program.bind (getMethod r (.object obj) (.sym r.splitSymbol)) fun
    | some f => call (.object f) (.object obj) [recv,limit]
    | _ => splitProgram r recv (.object obj) limit) = splitLookup δ r recv limit obj
  rw [run_bind,run_hook]
  apply congrArg (followed _)
  funext handler
  cases handler
  · exact run_ordinarySplit
  · exact run_call _ _ _

theorem customSplit (valid : require recv h h (.ok ()))
    (found : hook δ obj r.splitSymbol h start (.ok (some fn)))
    (called : dispatchCall δ (.object fn) (.object obj) [recv,limit] start f out) :
    Runs δ h (StringFn.split r recv (.object obj) limit) f out := by
  change run δ _ h f out
  rw [run_split,split]
  exact .inl ⟨h,(),valid,.inl ⟨_,some fn,found,called⟩⟩

theorem zero_limit {s : JSString} {err : Abrupt}
    (valid : require recv h h (.ok ()))
    (missing : hook δ obj r.splitSymbol h mid (.ok none))
    (converted : str δ r recv mid start (.ok s))
    (zero : splitLimit δ r limit start after (.ok 0))
    (bad : str δ r (.object obj) after f (.error err)) :
    Runs δ h (StringFn.split r recv (.object obj) limit) f (.error err) := by
  change run δ _ h f _
  rw [run_split,split]
  exact .inl ⟨_,(),valid,.inl ⟨_,none,missing,.inl ⟨_,s,converted,.inl ⟨_,0,zero,
    .inr ⟨_,bad,rfl⟩⟩⟩⟩⟩

end Ecma262.Runtime.StringAudit
