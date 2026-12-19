module

public import Ecma262.Runtime.Async

@[expose] public section

namespace Ecma262.Runtime

def GeneratorMethod.input (method : GeneratorMethod) (value : Value) : Outcome Value :=
  match method with
  | .next => .ok value
  | .returnValue => .error (.returned value)
  | .throwValue => .error (.thrown value)

def GeneratorRequest.input (req : GeneratorRequest) : Outcome Value :=
  req.method.input req.value

def generatorSlots (g : ObjectId) : Program GeneratorSlots := do
  required (← read g).generatorSlots

def updateGenerator (g : ObjectId) (change : GeneratorSlots → GeneratorSlots) : Program Unit := do
  let c ← read g
  let slots ← required c.generatorSlots
  write g {c with generatorSlots := some (change slots)}

def setGeneratorState (g : ObjectId) (state : GeneratorState) : Program Unit :=
  updateGenerator g fun slots => {slots with state}

def completeGeneratorRequest (r : Realm) (cap : PromiseCapability)
    (result : Except Value Value) (done : Bool) (creationRealm : Option Realm) : Program Unit := do
  match result with
  | .error e =>
    let _ ← call (.object cap.reject) .undefined [e]
  | .ok v =>
    let obj ← match creationRealm with
      | none => createIterResultObject r v done
      | some other => do
        let ctx :: _ ← Program.issue .contexts | required none
        Program.issue (.replaceTop {ctx with realm := other})
        let obj ← createIterResultObject other v done
        Program.issue (.replaceTop ctx)
        pure obj
    let _ ← call (.object cap.resolve) .undefined [.object obj]

/-- Remove the first request before calling either promise function. A
thenable lookup during resolution can itself enqueue further requests. -/
def asyncGeneratorCompleteStep (r : Realm) (g : ObjectId) (result : Except Value Value)
    (done : Bool) (creationRealm : Option Realm := none) : Program Unit := do
  let next ← required (← generatorSlots g).queue.head?
  updateGenerator g fun slots => {slots with queue := slots.queue.tail}
  completeGeneratorRequest r next.capability result done creationRealm

def asyncGeneratorUnwrapYieldResumption (r : Realm) (input : Outcome Value) : Program Value := do
  match input with
  | .error (.returned v) => .fail (.returned (← await r v))
  | other => .endWith other

def asyncGeneratorYield (r : Realm) (v : Value) : Program Value := do
  let ctx :: prev :: _ ← Program.issue .contexts | required none
  let g ← required ctx.generator
  asyncGeneratorCompleteStep r g (.ok v) false (some prev.realm)
  if let some req := (← generatorSlots g).queue.head? then
    return ← asyncGeneratorUnwrapYieldResumption r req.input
  setGeneratorState g .suspendedYield
  let input ← (Program.issue (.yieldValue v)).capture
  asyncGeneratorUnwrapYieldResumption r input

end Ecma262.Runtime
