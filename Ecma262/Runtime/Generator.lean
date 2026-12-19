module

public import Ecma262.Runtime.GeneratorYield
public import Ecma262.Runtime.ObjectBuiltins

@[expose] public section

namespace Ecma262.Runtime

def generatorStart (g : ObjectId) (body : Statement) : Program Unit := do
  let ctx :: rest ← Program.issue .contexts | required none
  let genContext := {ctx with generator := some g}
  Program.issue (.replaceContexts (genContext :: rest))
  .saveGenerator g genContext body .endWith

def asyncGeneratorStart (g : ObjectId) (body : Statement) : Program Unit := do
  updateGenerator g fun s => {s with queue := []}
  generatorStart g body

def evaluateGeneratorBody (r : Realm) (fn : ObjectId) (asynchronous : Bool)
    (instantiate : Program Unit) (body : Statement) : Program Value := do
  instantiate
  let proto ← getPrototypeFromConstructor r fn (fun realm => realm.generatorProto asynchronous)
  let g ← alloc {base := Ordinary.create (some proto), generatorSlots := some {asynchronous}}
  if asynchronous then asyncGeneratorStart g body else generatorStart g body
  return .object g

/-- The extra slots are supplied by the algorithm constructing the iterator.
Calling the closure is delayed until the first normal resumption. -/
def createIteratorFromClosure (body : Statement) (brand : Option JSString) (proto : ObjectId)
    (extra : Cell := {base := Ordinary.create none}) : Program ObjectId := do
  let g ← alloc {extra with base := Ordinary.create (some proto), generatorSlots := some {asynchronous := false,brand}}
  let ctx ← currentContext
  withContext {realm := ctx.realm,origin := ctx.origin} (generatorStart g body)
  return g

def listIteratorBody (r : Realm) (items : List Value) : Statement := do
  for v in items do
    let obj ← createIterResultObject r v false
    let _ ← Program.issue (.yieldValue (.object obj))
  return .normal (some .undefined)

def createListIteratorRecord (r : Realm) (items : List Value) : Program IteratorRecord := do
  let g ← createIteratorFromClosure (listIteratorBody r items) none r.iteratorProto
  return ⟨g,.object r.generatorNext,false⟩

def generatorValidate (value : Value) (brand : Option JSString) :
    Program (ObjectId × GeneratorState) := do
  let .object g := value | .raise .typeError
  let some slots := (← read g).generatorSlots | .raise .typeError
  if slots.asynchronous || slots.brand != brand || slots.state == .executing then
    return ← .raise .typeError
  return (g,slots.state)

def finishedGenerator (r : Realm) (result : Completion) : Program Value := do
  match result with
  | .throw e => .fail (.thrown e)
  | .returnValue v => return .object (← createIterResultObject r v true)
  | .normal _ => return .object (← createIterResultObject r .undefined true)
  | _ => required none

def resumeGeneratorContext (r : Realm) (g : ObjectId) (input : Outcome Value) :
    Program Value := do
  setGeneratorState g .executing
  match ← Program.issue (.driveGenerator g input) with
  | .paused (.yielding v) =>
    setGeneratorState g .suspendedYield
    return v
  | .paused (.awaitAt _) => required none
  | .finish result =>
    setGeneratorState g .completed
    finishedGenerator r result

def generatorResume (r : Realm) (value input : Value) (brand : Option JSString := none) :
    Program Value := do
  let (g,state) ← generatorValidate value brand
  if state == .completed then return .object (← createIterResultObject r .undefined true)
  resumeGeneratorContext r g (.ok input)

def generatorResumeAbrupt (r : Realm) (value : Value) (abrupt : Except Value Value)
    (brand : Option JSString := none) : Program Value := do
  let (g,state) ← generatorValidate value brand
  if state == .suspendedStart then
    setGeneratorState g .completed
    Program.issue (.discardGenerator g)
  if state == .completed || state == .suspendedStart then
    match abrupt with
    | .ok v => return .object (← createIterResultObject r v true)
    | .error v => return ← .fail (.thrown v)
  let input := match abrupt with
    | .ok v => Abrupt.returned v
    | .error v => .thrown v
  resumeGeneratorContext r g (.error input)

def generatorMethod (r : Realm) (method : GeneratorMethod) (recv v : Value) : Program Value :=
  match method with
  | .next => generatorResume r recv v
  | .returnValue => generatorResumeAbrupt r recv (.ok v)
  | .throwValue => generatorResumeAbrupt r recv (.error v)

end Ecma262.Runtime
