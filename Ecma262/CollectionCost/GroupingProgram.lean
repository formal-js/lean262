module

public import Ecma262.CollectionCost.GroupingData
public import Ecma262.CollectionCost.GroupingAppend
public import Ecma262.Runtime.Keyed

@[expose] public section

namespace Ecma262.CollectionCost.Grouping
open Collections Ecma262.Runtime

abbrev State := Nat × Buckets

/-- Only the loop accumulator and insertion algorithm change. The overflow
check remains before IteratorStepValue. The callback is protected by the
same IfAbruptCloseIterator and sees the same index and item. -/
def step (r : Realm) (it : IteratorRecord) (callback : Value)
    (s : State) : Program (State ⊕ Output) := do
  let (i,groups) := s
  if i ≥ (2^53-1 : Nat) then return ← closeWithError r it .typeError
  let some item ← it.takeValue r | return .inr (finish groups)
  let k ← it.onAbrupt r (call callback .undefined [item,.number (Number.ofInt i)])
  return .inl (i+1,accept groups k item)

def collect (r : Realm) (items callback : Value) : Program Output := do
  Program.fromResult items.requireObjectCoercible
  unless ← isCallable callback do return ← .raise .typeError
  let it ← getSyncIterator r items
  Program.repeatFrom (0,empty) (step r it callback)

def publish (r : Realm) (groups : Output) : Program Value := do
  let obj ← construct r.mapConstructor
  for (k,vs) in groups do
    let elements ← createArrayFromList r vs
    storeMap obj (appendRecord (← mapIndex obj) k (.object elements))
  return .object obj

def indexed (r : Realm) (items callback : Value) : Program Value := do
  publish r (← collect r items callback)

end Ecma262.CollectionCost.Grouping
