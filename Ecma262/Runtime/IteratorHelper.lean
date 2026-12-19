module

public import Ecma262.Runtime.IteratorLazy
public import Ecma262.Runtime.IteratorZip

@[expose] public section

namespace Ecma262.Runtime

def helperStep (r : Realm) (state : HelperState) : Program (Option (Value × HelperState)) := do
  match state with
  | .lazy s => return (← lazyStep r s).map fun (v,k) => (v,.lazy k)
  | .zip z => return (← Zip.step r z).map fun (v,k) => (v,.zip k)

def setHelperState (obj : ObjectId) (slots : HelperSlots) (state : HelperStatus) : Program Unit := do
  write obj {← read obj with helper := some {slots with status := state}}

def helperContext (obj : ObjectId) (slots : HelperSlots) : ExecutionContext :=
  {realm := slots.realm, generator := some obj, origin := slots.origin}

def helperDone (r : Realm) : Program Value := do
  return .object (← createIterResultObject r .undefined true)

/-- Executed in the closure's saved realm. A yielded iterator-result object
belongs to that realm. The final done object is created back in the caller. -/
def runHelperClosure (r : Realm) (state : HelperState) (closing : Bool) :
    Program (Option (ObjectId × HelperState)) := do
  if closing then return ← iteratorCloseAll r state.openIterators (.ok none)
  let some (value,next) ← helperStep r state | return none
  return some (← createIterResultObject r value false,next)

/-- GeneratorResume and GeneratorResumeAbrupt for the Iterator Helper brand.
The status becomes executing before control can reach getters or callbacks. -/
def resumeHelper (r : Realm) (obj : ObjectId) (slots : HelperSlots)
    (state : HelperState) (closing : Bool) : Program Value := do
  setHelperState obj slots .executing
  let result ← (withContext (helperContext obj slots)
    (exposeThrow slots.realm (runHelperClosure slots.realm state closing))).capture
  match result with
  | .error e =>
    setHelperState obj slots .completed
    .fail e
  | .ok none =>
    setHelperState obj slots .completed
    helperDone r
  | .ok (some (result,next)) =>
    setHelperState obj slots (.suspendedYield next)
    return .object result

def iteratorHelper (r : Realm) (recv : Value) (closing : Bool) : Program Value := do
  let obj ← requireObject recv
  let some slots := (← read obj).helper | .raise .typeError
  match slots.status with
  | .executing => .raise .typeError
  | .completed => helperDone r
  | .suspendedStart state =>
    if closing then
      setHelperState obj slots .completed
      iteratorCloseAll r state.openIterators (.ok ())
      return ← helperDone r
    resumeHelper r obj slots state false
  | .suspendedYield state => resumeHelper r obj slots state closing

end Ecma262.Runtime
