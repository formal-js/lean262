module

public import Ecma262.Runtime.PatternTypes
public import Ecma262.Runtime.GeneratorCreate
public import Ecma262.Runtime.Async

@[expose] public section

/-!
# Evaluation of destructuring patterns

BindingInitialization and DestructuringAssignmentEvaluation of object and
array patterns over the closures of their targets, initializers and
property names. The lowered `IR.Pattern` denotes these.
-/

namespace Ecma262.Runtime

namespace Destructuring

/-- Simple targets are evaluated before GetV or IteratorStepValue. A nested
pattern has no reference to resolve until its own evaluation begins. -/
def prepare (r : Realm) (strict : Bool) (env : Option EnvId) : PatternTarget → Program (Option Operand)
  | .bindingName name => do return some (.ref (← resolveBinding name strict env))
  | .expression x _ => do return some (← x)
  | .binding _ | .assignment _ => return none

def store (r : Realm) (env : Option EnvId) (target : PatternTarget)
    (lhs : Option Operand) (v : Value) : Program Unit := do
  match target with
  | .binding p => p.initialize v env
  | .assignment p => p.assign v
  | .expression _ _ =>
    let some ref := lhs | required none
    putValue r ref v
  | .bindingName _ =>
    let some (.ref ref) := lhs | required none
    if env.isSome then initializeReferencedBinding ref v
    else putValue r (.ref ref) v

def defaultValue (r : Realm) (e : PatternElement) (value : Value) : Program Value := do
  if value = .undefined then
    if let some rhs := e.init then return ← rhs.evaluate r e.target.assignedName
  return value

def keyed (r : Realm) (strict : Bool) (env : Option EnvId) (e : PatternElement)
    (source : Value) (k : Key) : Program Unit := do
  let lhs ← prepare r strict env e.target
  let v ← getV r source k
  store r env e.target lhs (← defaultValue r e v)

def properties (r : Realm) (strict : Bool) (env : Option EnvId)
    (items : List PatternProperty) (source : Value) : Program (List Key) := do
  let mut keys := []
  for p in items do
    let k ← p.name.eval
    keyed r strict env p.element source k
    keys := k :: keys
  return keys.reverse

def objectRest (r : Realm) (strict : Bool) (env : Option EnvId) (target : PatternTarget)
    (source : Value) (excluded : List Key) : Program Unit := do
  let lhs ← prepare r strict env target
  let obj ← ordinaryObjectCreate (some r.objectProto)
  copyDataProperties r obj source excluded
  store r env target lhs (.object obj)

def objectPattern (r : Realm) (strict : Bool) (items : List PatternProperty)
    (rest : Option PatternTarget) : InitializePattern := fun value env => do
  Program.fromResult value.requireObjectCoercible
  let keys ← properties r strict env items value
  if let some target := rest then objectRest r strict env target value keys

/-- Elisions use IteratorStep. A getter for the result's value is never
invoked for a skipped element. -/
def elision (r : Realm) (it : IteratorRecord) (width : Nat) :
    Program (IteratorRecord.Reply Unit) := do
  let mut current := it
  for _ in [:width] do
    if current.done then break
    let (next,out) ← current.step r
    if let .error err := out then return (next,.error err)
    current := next
  return (current,.ok ())

def stepValue (r : Realm) (it : IteratorRecord) : Program (IteratorRecord.Reply Value) := do
  if it.done then return (it,.ok .undefined)
  let (next,out) ← it.stepValue r
  return (next,out.map (·.getD .undefined))

/-- Preserve both the current [[Done]] flag and the completion kind.
An abrupt step marks the iterator done. An initializer or target expression
can throw or resume with a generator return while it is still open. -/
def iteratorElement (r : Realm) (strict : Bool) (env : Option EnvId)
    (it : IteratorRecord) (e : PatternElement) : Program (IteratorRecord.Reply Unit) := do
  match ← (prepare r strict env e.target).capture with
  | .error err => return (it,.error err)
  | .ok lhs =>
    let (next,out) ← stepValue r it
    match out with
    | .error err => return (next,.error err)
    | .ok v =>
      let work : Program Unit := do store r env e.target lhs (← defaultValue r e v)
      return (next,← work.capture)

def collectRest (r : Realm) (it : IteratorRecord) (array : ObjectId) :
    Program (IteratorRecord.Reply Unit) :=
  Program.repeatFrom (it,0) fun (current,index) => do
    if current.done then return .inr (current,.ok ())
    let (next,out) ← current.stepValue r
    match out with
    | .error err => return .inr (next,.error err)
    | .ok none => return .inr (next,.ok ())
    | .ok (some v) =>
      let put : Program Unit := do createDataPropertyOrThrow array (← indexKey index) v
      if let .error err ← put.capture then return .inr (next,.error err)
      return .inl (next,index + 1)

def iteratorRest (r : Realm) (strict : Bool) (env : Option EnvId)
    (it : IteratorRecord) (target : PatternTarget) : Program (IteratorRecord.Reply Unit) := do
  match ← (prepare r strict env target).capture with
  | .error err => return (it,.error err)
  | .ok lhs =>
    let array ← arrayCreate r 0
    let (next,out) ← collectRest r it array
    if let .error err := out then return (next,.error err)
    return (next,← (store r env target lhs (.object array)).capture)

def iteratorElements (r : Realm) (strict : Bool) (env : Option EnvId)
    (it : IteratorRecord) (items : List PatternEntry) (trailing : Nat)
    (rest : Option PatternTarget) : Program (IteratorRecord.Reply Unit) := do
  let mut current := it
  for entry in items do
    let (before,status) ← elision r current entry.holes
    if let .error err := status then return (before,.error err)
    let (after,out) ← iteratorElement r strict env before entry.element
    if let .error err := out then return (after,.error err)
    current := after
  let (last,status) ← elision r current trailing
  if let .error err := status then return (last,.error err)
  let some target := rest | return (last,.ok ())
  iteratorRest r strict env last target

def finishIterator (r : Realm) (reply : IteratorRecord.Reply Unit) : Program Unit :=
  if reply.1.done then .endWith reply.2 else reply.1.close r reply.2

def arrayPattern (r : Realm) (strict : Bool) (items : List PatternEntry)
    (trailing : Nat) (rest : Option PatternTarget) : InitializePattern := fun value env => do
  let it ← getSyncIterator r value
  finishIterator r (← iteratorElements r strict env it items trailing rest)

/-- DestructuringAssignmentEvaluation of `pattern = rhs`: the value of the
right-hand side is destructured and is the value of the expression. -/
def assignmentEvaluation (r : Realm) (pattern : AssignmentPatternCode) (rhs : Evaluation) :
    Evaluation := do
  let v ← evalValue r rhs
  pattern.assign v
  return .value v

end Destructuring
end Ecma262.Runtime
