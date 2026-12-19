module

public import Ecma262.Runtime.SortPolicy

@[expose] public section

namespace Ecma262.Runtime.Sort

/-- The record embeds the exact comparison result and, only in the default
string case, the observations needed to decide the permitted sort order. -/
def compareObserved (r : Realm) (comparator x y : Value) : Program Observation := do
  if x = .undefined ∧ y = .undefined then return ⟨.zero,none⟩
  if x = .undefined then return ⟨.one,none⟩
  if y = .undefined then return ⟨Number.one.unaryMinus,none⟩
  if comparator ≠ .undefined then
    let n ← interpret (toNumber r.options (← call comparator .undefined [x,y]))
    return ⟨if n.isNaN then .zero else n,none⟩
  let a ← interpret (toJSString r.options x)
  let b ← interpret (toJSString r.options y)
  let strings := some (a,b)
  if (← interpret (isLessThan r.options (.string a) (.string b) true)) == some true then
    return ⟨Number.one.unaryMinus,strings⟩
  if (← interpret (isLessThan r.options (.string b) (.string a) true)) == some true then
    return ⟨.one,strings⟩
  return ⟨.zero,strings⟩

def compareArrayElements (r : Realm) (x y comparator : Value) : Program Number := do
  return (← compareObserved r comparator x y).number

inductive Holes where
  | skip | readThrough

def collect (obj : ObjectId) (length : Nat) (holes : Holes) : Program (List Value) := do
  let mut items := []
  for i in [:length] do
    let k ← indexKey i
    let present ← match holes with
      | .skip => hasProperty obj k
      | .readThrough => pure true
    if present then items := (← get obj k) :: items
  return items.reverse

/-- Actual comparator calls are sequenced in the chosen order. Only a normal
return extends the history. A throw terminates the schedule at that heap. -/
inductive Schedule (δ : Dispatch) (policy : Policy) (obj : ObjectId) (cmp : Comparison)
    (items : List Value) (start : Heap) (defaultArray : Bool) :
    Heap → List (Event items.length) → Heap → Outcome (List Value) → Prop where
  | finish (decision : policy.next obj items h history = .finish π)
      (legal : Allowed δ obj cmp items start defaultArray history π) :
      Schedule δ policy obj cmp items start defaultArray h history h (.ok (permute items π))
  | abrupt (decision : policy.next obj items h history = .compare i j)
      (run : Runs δ h (cmp (items.get i) (items.get j)) h' (.error err)) :
      Schedule δ policy obj cmp items start defaultArray h history h' (.error err)
  | next (decision : policy.next obj items h history = .compare i j)
      (run : Runs δ h (cmp (items.get i) (items.get j)) h' (.ok obs))
      (rest : Schedule δ policy obj cmp items start defaultArray h'
        (⟨i,j,obs⟩ :: history) h'' result) :
      Schedule δ policy obj cmp items start defaultArray h history h'' result

inductive SortIndexedProperties (δ : Dispatch) (policy : Policy) (obj : ObjectId)
    (length : Nat) (cmp : Comparison) (holes : Holes) (defaultArray : Bool) :
    Heap → Heap → Outcome (List Value) → Prop where
  | failed (readFailure : Runs δ h (collect obj length holes) h' (.error err)) :
      SortIndexedProperties δ policy obj length cmp holes defaultArray h h' (.error err)
  | sorted (readItems : Runs δ h (collect obj length holes) h' (.ok items))
      (sort : Schedule δ policy obj cmp items h' defaultArray h' [] h'' result) :
      SortIndexedProperties δ policy obj length cmp holes defaultArray h h'' result

inductive Mode where
  | inPlace | copy
  deriving DecidableEq

def Mode.holes : Mode → Holes
  | .inPlace => .skip
  | .copy => .readThrough

/-- Array.prototype.sort returns the object itself when the length is
at most 1, before any indexed property is read. Array.prototype.toSorted
has no such step. -/
def Mode.returnsEarly (mode : Mode) (length : Nat) : Bool :=
  mode == .inPlace && decide (length ≤ 1)

structure Prepared where
  obj : ObjectId
  length : Nat
  destination : ObjectId

def prepare (r : Realm) (mode : Mode) (recv comparator : Value) : Program Prepared := do
  if comparator ≠ .undefined then
    unless ← isCallable comparator do return ← .raise .typeError
  let obj ← toObject r recv
  let length ← lengthOfArrayLike r obj
  let destination ← if mode == .copy then arrayCreate r length else pure obj
  return ⟨obj,length,destination⟩

def writeResult (mode : Mode) (state : Prepared) (items : List Value) : Program Value := do
  for (v,i) in items.zipIdx do
    let k ← indexKey i
    match mode with
    | .inPlace => set state.obj k v true
    | .copy => createDataPropertyOrThrow state.destination k v
  if mode == .inPlace then
    for i in [items.length:state.length] do deletePropertyOrThrow state.obj (← indexKey i)
  return .object state.destination

/-- Body-level relation, with the built-in execution context already active.
The sort order condition quantifies over possible runs, so these rules live
outside the mutually inductive runtime dispatch relation. -/
inductive Evaluate (δ : Dispatch) (policy : Policy) (r : Realm) (mode : Mode)
    (recv comparator : Value) : Heap → Heap → Outcome Value → Prop where
  | prepareError (error : Runs δ h (prepare r mode recv comparator) h' (.error err)) :
      Evaluate δ policy r mode recv comparator h h' (.error err)
  | early (beginSort : Runs δ h (prepare r mode recv comparator) h₁ (.ok state))
      (short : mode.returnsEarly state.length = true) :
      Evaluate δ policy r mode recv comparator h h₁ (.ok (.object state.obj))
  | sortError (beginSort : Runs δ h (prepare r mode recv comparator) h₁ (.ok state))
      (long : mode.returnsEarly state.length = false)
      (error : SortIndexedProperties δ policy state.obj state.length (compareObserved r comparator)
        mode.holes (comparator == .undefined) h₁ h₂ (.error err)) :
      Evaluate δ policy r mode recv comparator h h₂ (.error err)
  | write (beginSort : Runs δ h (prepare r mode recv comparator) h₁ (.ok state))
      (long : mode.returnsEarly state.length = false)
      (sort : SortIndexedProperties δ policy state.obj state.length (compareObserved r comparator)
        mode.holes (comparator == .undefined) h₁ h₂ (.ok items))
      (finish : Runs δ h₂ (writeResult mode state items) h₃ result) :
      Evaluate δ policy r mode recv comparator h h₃ result

def ArraySort (δ : Dispatch) (policy : Policy) (r : Realm) := Evaluate δ policy r .inPlace
def ArrayToSorted (δ : Dispatch) (policy : Policy) (r : Realm) := Evaluate δ policy r .copy

end Ecma262.Runtime.Sort
