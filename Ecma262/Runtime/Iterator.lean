module

public import Ecma262.Runtime.ObjectBuiltins
public import Ecma262.Math

@[expose] public section

namespace Ecma262.Runtime

def getIteratorDirect (obj : ObjectId) : Program IteratorRecord := do
  return { iterator := obj, nextMethod := ← get obj (key "next") }

def getIteratorFromMethod (v : Value) (method : ObjectId) : Program IteratorRecord := do
  getIteratorDirect (← requireObject (← call (.object method) v))

def getSyncIterator (r : Realm) (v : Value) : Program IteratorRecord := do
  let some f ← getMethod r v (.sym r.iteratorSymbol) | .raise .typeError
  getIteratorFromMethod v f

def getIteratorFlattenable (r : Realm) (v : Value) (strings : Bool) : Program IteratorRecord := do
  if v.kind ≠ .object ∧ (strings = false ∨ v.kind ≠ .string) then return ← .raise .typeError
  match ← getMethod r v (.sym r.iteratorSymbol) with
  | some method => getIteratorFromMethod v method
  | none => getIteratorDirect (← requireObject v)

def iteratorComplete (r : Realm) (result : ObjectId) : Program Bool := do
  return (← get result (key "done")).toBoolean r.options.web

def iteratorValue (result : ObjectId) := get result (key "value")

namespace IteratorRecord
/-- Updated record accompanies even the abrupt result. This is observable
in algorithms that inspect [[Done]] before deciding to close. -/
abbrev Reply (α : Type) := IteratorRecord × Outcome α

def finish (it : IteratorRecord) : IteratorRecord := { it with done := true }
def next (it : IteratorRecord) (arg : Option Value := none) : Program (Reply ObjectId) := do
  let response ← (call it.nextMethod (.object it.iterator) arg.toList).capture
  match response with
  | .error err => return (it.finish,.error err)
  | .ok (.object result) => return (it,.ok result)
  | .ok _ => return (it.finish,.error (.fault .typeError))

def step (it : IteratorRecord) (r : Realm) : Program (Reply (Option ObjectId)) := do
  let (record,reply) ← it.next
  match reply with
  | .error err => return (record,.error err)
  | .ok obj =>
    match ← (iteratorComplete r obj).capture with
    | .error err => return (record.finish,.error err)
    | .ok true => return (record.finish,.ok none)
    | .ok false => return (record,.ok (some obj))

def stepValue (it : IteratorRecord) (r : Realm) : Program (Reply (Option Value)) := do
  let (record,reply) ← it.step r
  match reply with
  | .error err => return (record,.error err)
  | .ok none => return (record,.ok none)
  | .ok (some obj) =>
    match ← (iteratorValue obj).capture with
    | .error err => return (record.finish,.error err)
    | .ok x => return (record,.ok (some x))

/-- For consumers that terminate immediately on error or exhaustion,
the record is unchanged on the sole path returning another element. -/
def takeValue (it : IteratorRecord) (r : Realm) : Program (Option Value) := do
  Program.endWith (← it.stepValue r).2

/-- IteratorClose and AsyncIteratorClose give precedence to a pending
throw. A generator return can be pending here while an expression unwinds.
A failure looking up, calling or awaiting return then supersedes it. -/
def closeDecision (pending : Outcome α) (inner : Outcome (Option Value)) : Outcome α :=
  match pending,inner with
  | .error (.fault _),_ | .error (.thrown _),_ => pending
  | _,.error e => .error e
  | _,.ok none | _,.ok (some (.object _)) => pending
  | _,.ok (some _) => .error (.fault .typeError)

def closeWith (it : IteratorRecord) (r : Realm) (pending : Outcome α)
    (afterCall : Value → Program Value) : Program α := do
  let inner : Program (Option Value) := do
    let recv := Value.object it.iterator
    let some method ← getMethod r recv (key "return") | return none
    let answer ← call (.object method) recv
    return some (← afterCall answer)
  Program.endWith (closeDecision pending (← inner.capture))

def close (it : IteratorRecord) (r : Realm) (pending : Outcome α) :=
  it.closeWith r pending Program.done

def toList (it : IteratorRecord) (r : Realm) : Program (List Value) :=
  Program.repeatFrom [] fun rev => do
    match ← it.takeValue r with
    | none => return .inr rev.reverse
    | some x => return .inl (x :: rev)

theorem close_preserves_throw (v : Value) (reply : Outcome (Option Value)) :
    closeDecision (α := α) (.error (.thrown v)) reply = .error (.thrown v) := rfl

theorem close_preserves_fault (e : Fault) (reply : Outcome (Option Value)) :
    closeDecision (α := α) (.error (.fault e)) reply = .error (.fault e) := rfl

theorem close_error_over_return (v : Value) (e : Abrupt) :
    closeDecision (α := α) (.error (.returned v)) (.error e) = .error e := rfl

theorem close_error_priority (pending cleanup : Abrupt) :
    closeDecision (α := α) (.error pending) (.error cleanup) =
      .error (match pending with | .returned _ => cleanup | _ => pending) := by
  cases pending <;> rfl

theorem close_requires_object (a : α) (v : Value) (h : v.kind ≠ .object) :
    closeDecision (.ok a) (.ok (some v)) = .error (.fault .typeError) := by
  cases v <;> simp_all [Value.kind,closeDecision]
end IteratorRecord

/-- Allocate the error in the realm of the operation before looking
up return. Cleanup sees the allocated object in the heap and cannot
replace the pending throw, even if it throws an exception itself. -/
def closeWithError (r : Realm) (it : IteratorRecord) (err : Fault) : Program α := do
  let obj ← alloc {base := Ordinary.create (some (r.errorProto (.native err))), errorData := true}
  it.close r (.error (.thrown (.object obj)))

/-- Reuse a value thrown by user code. Internal faults are materialized
at this point because lookup or invocation of return can call user code. -/
def IteratorRecord.onAbrupt (it : IteratorRecord) (r : Realm) (work : Program α) : Program α := do
  match ← work.capture with
  | .ok x => return x
  | .error (.fault err) => closeWithError r it err
  | .error e => it.close r (.error e)

/-- A fault denotes an exception that still needs its identity. Resolve
it before invoking any further return method, including when the fault
arose during the previous close. -/
def withIteratorCompletion (r : Realm) (p : Outcome α) (k : Outcome α → Program α) : Program α :=
  match p with
  | .error (.fault err) => do
    let obj ← alloc {base := Ordinary.create (some (r.errorProto (.native err))), errorData := true}
    k (.error (.thrown (.object obj)))
  | p => k p

def closeInOrder (r : Realm) : List IteratorRecord → Outcome α → Program α
  | [],p => withIteratorCompletion r p Program.endWith
  | it :: tail,p => withIteratorCompletion r p fun current => do
    let next ← (it.close r current).capture
    closeInOrder r tail next

def iteratorCloseAll (r : Realm) (its : List IteratorRecord) (pending : Outcome α) :
    Program α :=
  closeInOrder r its.reverse pending

def ifAbruptCloseIterators (r : Realm) (its : List IteratorRecord) (work : Program α) :
    Program α := do
  match ← work.capture with
  | .ok x => return x
  | .error e => iteratorCloseAll r its (.error e)

def createIterResultObject (r : Realm) (value : Value) (done : Bool) : Program ObjectId := do
  let obj ← ordinaryObjectCreate (some r.objectProto)
  createDataPropertyOrThrow obj (key "value") value
  createDataPropertyOrThrow obj (key "done") (.boolean done)
  return obj

def consumeEntry (r : Realm) (it : IteratorRecord) (item : Value)
    (adder : Value → Value → Program Unit) : Program (Unit ⊕ Unit) :=
  it.onAbrupt r do
    let entry ← requireObject item
    let k ← get entry (key "0")
    let v ← get entry (key "1")
    adder k v
    return .inl ()
def consumeEntries (r : Realm) (iterable : Value) (adder : Value → Value → Program Unit) :
    Program Unit := do
  let it ← getSyncIterator r iterable
  Program.repeatFrom () fun _ => do
    let some item ← it.takeValue r | return .inr ()
    consumeEntry r it item adder

def addEntriesFromIterable (r : Realm) (target : ObjectId) (items adder : Value) :
    Program Value := do
  consumeEntries r items fun k v => do
    let _ ← call adder (.object target) [k,v]
  return .object target

abbrev Groups (α : Type) := List (α × List Value)
def addToGroup [DecidableEq α] (k : α) (v : Value) : Groups α → Groups α
  | [] => [(k,[v])]
  | (name,vs) :: groups =>
    if k = name then (name,vs ++ [v]) :: groups else (name,vs) :: addToGroup k v groups

def groupByStep [DecidableEq α] (r : Realm) (it : IteratorRecord) (callback : Value)
    (coerce : Value → Program α) : Nat × Groups α → Program ((Nat × Groups α) ⊕ Groups α) :=
  fun (i,groups) => do
    if i ≥ (2^53-1 : Nat) then return ← closeWithError r it .typeError
    let some item ← it.takeValue r | return .inr groups
    let name ← it.onAbrupt r do
      coerce (← call callback .undefined [item,.number (Number.ofInt i)])
    return .inl (i+1, addToGroup name item groups)

def groupBy [DecidableEq α] (r : Realm) (items callback : Value)
    (coerce : Value → Program α) : Program (Groups α) := do
  Program.fromResult items.requireObjectCoercible
  unless ← isCallable callback do return ← .raise .typeError
  let it ← getSyncIterator r items
  Program.repeatFrom (0,[]) (groupByStep r it callback coerce)

def objectGroupBy (r : Realm) (items callback : Value) : Program Value := do
  let groups ← groupBy r items callback (propertyKey r)
  let obj ← ordinaryObjectCreate none
  for (k,vs) in groups do
    createDataPropertyOrThrow obj k (.object (← createArrayFromList r vs))
  return .object obj

def sumPrecise (r : Realm) (items : Value) : Program Value := do
  Program.fromResult items.requireObjectCoercible
  let it ← getSyncIterator r items
  Program.repeatFrom (Math.Sum.minusZero, (0 : Nat)) fun (s,n) => do
    match Math.sumPreciseStep s n (← it.takeValue r) with
    | .done x => return .inr (.number x)
    | .closeWith err => closeWithError r it err
    | .requestNext state count => return .inl (state,count)

end Ecma262.Runtime
