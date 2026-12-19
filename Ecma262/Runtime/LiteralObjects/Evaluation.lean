module

public import Ecma262.Runtime.LiteralTypes
public import Ecma262.Runtime.GeneratorCreate
public import Ecma262.Runtime.Async

@[expose] public section

/-!
# Evaluation of array and object literals

The runtime semantics that the lowered `IR.Code.array` and `IR.Code.object`
denote: ArrayAccumulation and PropertyDefinitionEvaluation over the closures
of the elements and property definitions.
-/

namespace Ecma262.Runtime.LiteralObjects

/-- Elision `,` sets length once. Each preceding recursive production
increments the starting index passed to that operation. -/
def accumulateElision (obj : ObjectId) (index width : Nat) : Program Nat := do
  let length := index + width
  set obj lengthKey (.number (Number.ofInt length)) true
  return length

def addElement (obj : ObjectId) (index : Nat) (value : Value) : Program Nat := do
  createDataPropertyOrThrow obj (← indexKey index) value
  return index+1

/-- The spread loop interleaves steps and definitions without first
materializing the iterator contents. A failed IteratorStepValue propagates. -/
def accumulateSpread (r : Realm) (obj : ObjectId) (index : Nat) (expr : Evaluation) :
    Program Nat := do
  let it ← getSyncIterator r (← evalValue r expr)
  Program.repeatFrom index fun next => do
    let some v ← it.takeValue r | return .inr next
    return .inl (← addElement obj next v)

def arrayAccumulation (r : Realm) (obj : ObjectId) (index : Nat)
    (items : List LiteralElement) : Program Nat :=
  items.foldlM (fun next item => do
    match item with
    | .elision width => accumulateElision obj next width
    | .single expr => addElement obj next (← evalValue r expr)
    | .spread expr => accumulateSpread r obj next expr) index

def arrayLiteral (r : Realm) (items : List LiteralElement) : Program Value := do
  let obj ← arrayCreate r 0
  let _ ← arrayAccumulation r obj 0 items
  return .object obj

def computedName (r : Realm) (expr : Evaluation) : LiteralName :=
  ⟨true, do propertyKey r (← evalValue r expr)⟩

def textName (s : JSString) : LiteralName := ⟨false,.done (.str s)⟩

/-- A valid literal can decode to more code units than a String can
hold. Reaching Evaluation of its name then requires an unavailable SV.
This is neither a computed name nor an ECMAScript exception. -/
def unavailableName : LiteralName := ⟨false,required none⟩

def numericName (r : Realm) (v : Value) : LiteralName :=
  ⟨false,do return .str (← interpret (toJSString r.options v))⟩

def protoSetter (parseJSON computed : Bool) (name : Key) : Bool :=
  !parseJSON && !computed && name == key "__proto__"

def definePair (r : Realm) (obj : ObjectId) (name : LiteralName) (expr : Evaluation)
    (named : Option ((Key ⊕ PrivateName) → Program Value)) (parseJSON : Bool) : Program Unit := do
  let k ← name.eval
  let setter := protoSetter parseJSON name.computed k
  let v ← match named with
    | some make => if setter then evalValue r expr else make (.inl k)
    | none => evalValue r expr
  if setter then
    match v with
    | .object proto => let _ ← invoke obj (.setProto (some proto))
    | .null => let _ ← invoke obj (.setProto none)
    | _ => pure ()
    return ()
  createDataPropertyOrThrow obj k v

def propertyDefinitionEvaluation (r : Realm) (obj : ObjectId)
    (items : List LiteralDefinition) (parseJSON : Bool := false) : Program Unit := do
  for item in items do
    match item with
    | .oversizedShorthand _ => required none
    | .shorthand s expr => createDataPropertyOrThrow obj (.str s) (← evalValue r expr)
    | .spread expr => copyDataProperties r obj (← evalValue r expr) []
    | .pair name expr named => definePair r obj name expr named parseJSON
    | .method define => define obj

def objectLiteral (r : Realm) (items : List LiteralDefinition)
    (parseJSON : Bool := false) : Program Value := do
  let obj ← ordinaryObjectCreate (some r.objectProto)
  propertyDefinitionEvaluation r obj items parseJSON
  return .object obj

end Ecma262.Runtime.LiteralObjects
