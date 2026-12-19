module

public import Ecma262.Runtime.GeneratorYield

@[expose] public section

namespace Ecma262.Runtime

/-- Yield first awaits an ordinary async generator's argument. A sync
generator allocates its IteratorResult in the current realm. The command
resumes with a normal, throw, or return completion. -/
def yieldForKind (r : Realm) (arg : Value) (kind : Option Bool) : Program Value := do
  if kind = some true then
    asyncGeneratorYield r (← await r arg)
  else
    let result ← createIterResultObject r arg false
    Program.issue (.yieldValue (.object result))

def yieldOp (r : Realm) (arg : Value) : Program Value := do
  yieldForKind r arg (← Program.issue .generatorKind)

namespace YieldDelegate

/-- Continue with the received completion or complete the expression
normally. An outer ReturnCompletion exits the program abruptly. -/
abbrev Step := Outcome Value ⊕ Value

def waitForResult (r : Realm) (asyncMode : Bool) (v : Value) : Program Value :=
  if asyncMode then await r v else return v

/-- A sync delegate yields the actual object, preserving its identity
and never getting its value property. An async delegate gets value once,
outside Completion(AsyncGeneratorYield(...)), and does not await it. -/
def forward (r : Realm) (asyncMode : Bool) (inner : ObjectId) : Program Step := do
  if asyncMode then
    let value ← iteratorValue inner
    return .inl (← (asyncGeneratorYield r value).capture)
  else
    return .inl (← (Program.issue (.yieldValue (.object inner))).capture)

def result (r : Realm) (asyncMode returning : Bool) (inner : Value) : Program Step := do
  let obj ← requireObject inner
  if ← iteratorComplete r obj then
    let value ← iteratorValue obj
    if returning then return ← .fail (.returned value)
    return .inr value
  forward r asyncMode obj

/-- All three delegate methods receive one argument, including undefined
on the first next. The object check follows Await for async delegates. -/
def invokeMethod (r : Realm) (asyncMode returning : Bool) (it : IteratorRecord)
    (method input : Value) : Program Step := do
  let raw ← call method (.object it.iterator) [input]
  result r asyncMode returning (← waitForResult r asyncMode raw)

def onThrow (r : Realm) (asyncMode : Bool) (it : IteratorRecord) (reason : Value) :
    Program Step := do
  if let some method ← getMethod r (.object it.iterator) (key "throw") then
    return ← invokeMethod r asyncMode false it (.object method) reason
  -- A normal close completion makes any cleanup failure take precedence
  -- over the TypeError for the missing throw method.
  if asyncMode then
    asyncIteratorClose it r (.ok ()) (await r)
  else
    it.close r (.ok ())
  .raise .typeError

def onReturn (r : Realm) (asyncMode : Bool) (it : IteratorRecord) (v : Value) : Program Step := do
  if let some method ← getMethod r (.object it.iterator) (key "return") then
    return ← invokeMethod r asyncMode true it (.object method) v
  .fail (.returned (← waitForResult r asyncMode v))

def step (r : Realm) (asyncMode : Bool) (it : IteratorRecord)
    (received : Outcome Value) : Program Step := do
  match received with
  | .ok value => invokeMethod r asyncMode false it it.nextMethod value
  | .error (.returned value) => onReturn r asyncMode it value
  | .error e => onThrow r asyncMode it (← thrownValue r e)

def run (r : Realm) (asyncMode : Bool) (it : IteratorRecord) : Program Value :=
  Program.repeatFrom (.ok .undefined) (step r asyncMode it)

end YieldDelegate

/-- In yield* the generator kind is obtained before evaluation of the
operand. For a nondelegating yield the argument is evaluated first. -/
def evaluateYield (r : Realm) (arg : Option Evaluation) (delegated : Bool) : Program Value := do
  if delegated then
    let some asyncMode ← Program.issue .generatorKind | required none
    let some expr := arg | required none
    let value ← evalValue r expr
    YieldDelegate.run r asyncMode (← getIteratorByKind r value asyncMode)
  else
    match arg with
    | none => yieldOp r .undefined
    | some expr => yieldOp r (← evalValue r expr)

end Ecma262.Runtime
