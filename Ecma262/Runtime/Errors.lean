module

public import Ecma262.Runtime.Keyed

@[expose] public section

namespace Ecma262.Runtime

def ErrorKind.name : ErrorKind → JSString
  | .base => lit "Error"
  | .native .rangeError => lit "RangeError"
  | .native .typeError => lit "TypeError"
  | .native .syntaxError => lit "SyntaxError"
  | .native .referenceError => lit "ReferenceError"
  | .native .uriError => lit "URIError"
  | .eval => lit "EvalError"
  | .aggregate => lit "AggregateError"
  | .suppressed => lit "SuppressedError"

def ErrorKind.arity : ErrorKind → Nat
  | .aggregate => 2
  | .suppressed => 3
  | _ => 1

def errorKinds : List ErrorKind :=
  [.base,.eval,.native .rangeError,.native .referenceError,.native .syntaxError,
   .native .typeError,.native .uriError,.aggregate,.suppressed]

def errorCell (proto : ObjectId) : Cell :=
  {base := Ordinary.create (some proto), errorData := true}

def installErrorCause (obj : ObjectId) (options : Value) : Program Unit := do
  if let .object opts := options then
    if ← hasProperty opts (key "cause") then
      createNonEnumerableDataPropertyOrThrow obj (key "cause") (← get opts (key "cause"))

def installSuppressed (obj : ObjectId) (error suppressed : Value) : Program Unit := do
  createNonEnumerableDataPropertyOrThrow obj (key "error") error
  createNonEnumerableDataPropertyOrThrow obj (key "suppressed") suppressed

def errorConstructor (r : Realm) (active : ObjectId) (nt : Option ObjectId)
    (kind : ErrorKind) (args : List Value) : Program ObjectId := do
  let proto ← getPrototypeFromConstructor r (nt.getD active) (fun realm => realm.errorProto kind)
  let obj ← alloc (errorCell proto)
  let message := argument args (kind.arity - 1)
  if message ≠ .undefined then
    let s ← interpret (toJSString r.options message)
    createNonEnumerableDataPropertyOrThrow obj (key "message") (.string s)
  match kind with
  | .suppressed => installSuppressed obj (argument args 0) (argument args 1)
  | _ =>
    installErrorCause obj (argument args kind.arity)
    if kind = .aggregate then
      let it ← getSyncIterator r (argument args 0)
      let a ← createArrayFromList r (← it.toList r)
      createNonEnumerableDataPropertyOrThrow obj (key "errors") (.object a)
  return obj

def isError : Value → Program Bool
  | .object obj => do return (← read obj).hasErrorData
  | _ => return false

def errorString (r : Realm) (receiver : Value) : Program Value := do
  let obj ← requireObject receiver
  let rawName ← get obj (key "name")
  let name ← if rawName = .undefined then pure (lit "Error")
             else interpret (toJSString r.options rawName)
  let rawMessage ← get obj (key "message")
  let msg ← if rawMessage = .undefined then pure JSString.empty
            else interpret (toJSString r.options rawMessage)
  if name.val.isEmpty then return .string msg
  if msg.val.isEmpty then return .string name
  return .string (← buildString (name.val ++ [58,32] ++ msg.val))

/-- Internal faults become fresh objects of the throwing realm before a
caller in another realm can observe them. A thrown JS value is preserved. -/
def thrownValue (r : Realm) : Abrupt → Program Value
  | .returned v => .fail (.returned v)
  | .thrown v => return v
  | .fault kind => do return .object (← alloc (errorCell (r.errorProto (.native kind))))

def exposeThrow (r : Realm) (p : Program α) : Program α := do
  match ← p.capture with
  | .ok value => return value
  | .error e => .fail (.thrown (← thrownValue r e))

theorem Runs.expose_normal (r : Realm) (run : Runs δ h p h' (.ok x)) :
    Runs δ h (exposeThrow r p) h' (.ok x) := by
  apply Runs.bind_normal run.capture
  exact .done

theorem Runs.expose_thrown (r : Realm) (run : Runs δ h p h' (.error (.thrown e))) :
    Runs δ h (exposeThrow r p) h' (.error (.thrown e)) := by
  apply Runs.bind_normal run.capture
  exact .done

theorem Runs.expose_fault (r : Realm) (run : Runs δ h p h' (.error (.fault kind)))
    (fresh : h'.objects o = none) : Runs δ h (exposeThrow r p)
      (h'.set o (errorCell (r.errorProto (.native kind)))) (.error (.thrown (.object o))) := by
  apply Runs.bind_normal run.capture
  exact .step (.alloc fresh) .done

end Ecma262.Runtime
