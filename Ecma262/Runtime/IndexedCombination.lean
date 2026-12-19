module

public import Ecma262.Runtime.Iterator
public import Ecma262.CollectionCost.Combine

@[expose] public section

namespace Ecma262.Runtime
open Collections CollectionCost

def setIndexData (o : ObjectId) : Program (Storage Unit) := do
  let some s := (← read o).setStorage | .raise .typeError
  return s

namespace IndexedCombination
open CollectionCost.Combination

abbrev Machine := Combination.State IteratorRecord

def action (r : Realm) (obj : ObjectId) (other : Value) (record : SetRecord) :
    Request IteratorRecord → Program (Machine ⊕ Value)
  | .getIterator next => do
    let it ← getIteratorFromMethod other record.keysMethod
    return .inl (.inl (next it (← setIndexData obj)))
  | .has k next => do
    let answer ← call (.object record.hasMethod) other [k]
    return .inl (.inl (next (answer.toBoolean r.options.web)))
  | .stepIterator it next => do
    let v ← it.takeValue r
    return .inl (.inl (next (← setIndexData obj) v))
  | .closeIterator it next => do
    it.close r (.ok ())
    return .inl (.inl next)
  | .returnFlag b => return .inr (.boolean b)
  | .createSet ys => do
    let id ← alloc {base := Ordinary.create (some r.setProto), setStorage := some ys}
    return .inr (.object id)

def body (r : Realm) (obj : ObjectId) (other : Value) (record : SetRecord)
    (state : Machine) : Program (Machine ⊕ Value) := do
  let current ← setIndexData obj
  action r obj other record (match state with
    | .inl stage => Combination.advance current stage
    | .inr ready => ready)

end IndexedCombination

/-- Both copies point to persistent indexes. The key iterator may mutate
the receiver before the copy for union and symmetric difference. -/
def setCombine (r : Realm) (obj : ObjectId) (op : SetOp) (other : Value) : Program Value := do
  let record ← interpret (getSetRecord r.options other)
  let data ← setIndexData obj
  Program.repeatFrom (Combination.start op data record.size)
    (IndexedCombination.body r obj other record)

end Ecma262.Runtime
