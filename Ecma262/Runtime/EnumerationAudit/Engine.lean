module

public import Ecma262.Runtime.EnumerationAudit.Plan
public import Ecma262.Runtime.ForIn

@[expose] public section

namespace Ecma262.Runtime.Enumeration

/-- Reject an inconsistent proposal by leaving it without a transition.
It must not create a new catchable exception or a spurious result. -/
def checked (test : Prop) [Decidable test] (body : Program α) : Program α :=
  if test then body else required none

/-- Process a single private work-list action. The observed descriptor
and the keys and prototype are obtained by invoking the actual internal
methods, in the heap left by all prior actions. -/
def act (f : Frontier) : Action → Program Frontier
  | .ownKeys => do
    let obj ← required f.current
    checked (f.unprocessed = none) do
      let keys ← invoke obj .ownKeys
      return {f with unprocessed := some (stringKeysOnly keys)}
  | .refresh additions => do
    let obj ← required f.current
    let pending ← required f.unprocessed
    let keys ← invoke obj .ownKeys
    checked (additions.Nodup ∧
      ∀ k ∈ additions, Key.str k ∈ keys ∧ k ∉ pending ∧ k ∉ f.visited) do
      return {f with unprocessed := some (pending ++ additions)}
  | .take left name right =>
    checked (f.unprocessed = some (left ++ name :: right)) do
      if name ∈ f.visited then return {f with unprocessed := some (left ++ right)}
      let obj ← required f.current
      let desc ← invoke obj (.own (.str name))
      return f.process name (left ++ right) desc
  | .parent => do
    let obj ← required f.current
    checked (f.unprocessed = some []) do
      let proto ← invoke obj .getProto
      return {f with current := proto,unprocessed := none}

/-- Neither emission nor final exhaustion consults the object again.
The buffer stores names whose descriptors were already processed. -/
def perform (f : Frontier) : Plan → Program (Frontier × Option JSString)
  | .more action tail => do perform (← act f action) tail
  | .emit left name right =>
    checked (f.ready = left ++ name :: right) do
      return ({f with ready := left ++ right,delivered := name :: f.delivered},some name)
  | .done =>
    checked (f.current = none ∧ f.unprocessed = none ∧ f.ready = []) do
      return (f,none)

/-- Switching away from immediate delivery retains all visited and
pending keys. A fresh level has no snapshot, whereas a suspended empty
snapshot must still consult the prototype. Delivered records history
from the switch onward. Earlier deliveries are already in visited. -/
def resumeFrontier (state : ForInIterator) : Frontier :=
  state.buffered.getD {
    current := state.object
    unprocessed := if state.objectVisited then some state.remaining else none
    visited := state.visited.reverse }

/-- Disable the immediate algorithm once a queue may exist. Both the
reference and scheduled algorithms assert an active object before
processing anything. Future proposals must resume this actual queue. -/
def parked (f : Frontier) : ForInIterator :=
  {object := none, buffered := some f}

def finishBuffered (r : Realm) (id : ObjectId) (f : Frontier)
    (result : Option JSString) : Program Value := do
  writeForIn id (parked f)
  let value := (result.map Value.string).getD .undefined
  return .object (← createIterResultObject r value result.isNone)

def bufferedNext (r : Realm) (recv : Value) (plan : Plan) : Program Value := do
  let .object id := recv | required none
  let state ← required (← read id).forInIterator
  let (f,result) ← perform (resumeFrontier state) plan
  finishBuffered r id f result

end Ecma262.Runtime.Enumeration
