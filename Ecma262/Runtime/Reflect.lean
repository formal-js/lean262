module

public import Ecma262.Runtime.Context

@[expose] public section

namespace Ecma262.Runtime
def requireObject : Value → Program ObjectId
  | .object o => .done o
  | _ => .raise .typeError

def propertyKey (r : Realm) (v : Value) := interpret (toPropertyKey r.options v)

def invokeValue (r : Realm) (recv : Value) (k : Key) (args : List Value := []) : Program Value := do
  call (← getV r recv k) recv args

def descriptorObject (r : Realm) (o : ObjectId) (k : Key) : Program Value := do
  fromPropertyDescriptor r ((← invoke o (.own k)).map fullDescriptor)

def proxyRevocable (r : Realm) (target handler : Value) : Program Value := do
  let p ← proxyCreate target handler
  let base := ((Ordinary.create (some r.functionProto)).put lengthKey
    ⟨.data (.number .zero) false,false,true⟩).put (key "name")
      ⟨.data (.string JSString.empty) false,false,true⟩
  let fn ← alloc { base, realm := some r, initialName := some JSString.empty, callable := true, flavor := .revoker (some p) }
  let result ← ordinaryObjectCreate (some r.objectProto)
  createDataPropertyOrThrow result (key "proxy") (.object p)
  createDataPropertyOrThrow result (key "revoke") (.object fn)
  return .object result

def proxyConstructor (newTarget : Option ObjectId) (target handler : Value) : Program Value := do
  if newTarget.isNone then return ← .raise .typeError
  return .object (← proxyCreate target handler)

namespace Reflect
def apply (r : Realm) (target thisArg args : Value) : Program Value := do
  unless ← isCallable target do return ← .raise .typeError
  let items ← createListFromArrayLike r args Program.done
  prepareForTailCall
  call target thisArg items

def construct (r : Realm) (target args : Value) (newTarget : Option Value) : Program Value := do
  unless ← isConstructor target do return ← .raise .typeError
  if let some nt := newTarget then
    unless ← isConstructor nt do return ← .raise .typeError
  let items ← createListFromArrayLike r args Program.done
  let f ← requireObject target
  let nt ← requireObject (newTarget.getD target)
  return .object (← Runtime.construct f items (some nt))

def defineProperty (r : Realm) (target name attrs : Value) : Program Value := do
  let o ← requireObject target
  let k ← propertyKey r name
  let d ← toPropertyDescriptor r attrs
  return .boolean (← invoke o (.defineOwn k d))

def deleteProperty (r : Realm) (target name : Value) : Program Value := do
  let o ← requireObject target
  return .boolean (← invoke o (.delete (← propertyKey r name)))

def get (r : Realm) (target name : Value) (receiver : Option Value) : Program Value := do
  let o ← requireObject target
  let k ← propertyKey r name
  invoke o (.get k (receiver.getD target))

def getOwnPropertyDescriptor (r : Realm) (target name : Value) : Program Value := do
  let o ← requireObject target
  descriptorObject r o (← propertyKey r name)

def getPrototypeOf (target : Value) : Program Value := do
  return protoValue (← invoke (← requireObject target) .getProto)

def has (r : Realm) (target name : Value) : Program Value := do
  let o ← requireObject target
  return .boolean (← hasProperty o (← propertyKey r name))

def isExtensible (target : Value) : Program Value := do
  return .boolean (← Runtime.isExtensible (← requireObject target))

def ownKeys (r : Realm) (target : Value) : Program Value := do
  let keys ← invoke (← requireObject target) .ownKeys
  return .object (← createArrayFromList r (keys.map keyValue))

def preventExtensions (target : Value) : Program Value := do
  return .boolean (← invoke (← requireObject target) .prevent)

def set (r : Realm) (target name value : Value) (receiver : Option Value) : Program Value := do
  let o ← requireObject target
  let k ← propertyKey r name
  return .boolean (← invoke o (.set k value (receiver.getD target)))

def setPrototypeOf (target proto : Value) : Program Value := do
  let o ← requireObject target
  let p ← asProto proto
  return .boolean (← invoke o (.setProto p))
end Reflect

inductive Level where | sealed | frozen
  deriving DecidableEq

def setIntegrityLevel (o : ObjectId) (level : Level) : Program Bool := do
  unless ← invoke o .prevent do return false
  let keys ← invoke o .ownKeys
  for k in keys do
    let locked : Descriptor := { configurable := some false }
    match level with
    | .sealed => definePropertyOrThrow o k locked
    | .frozen =>
      if let some p ← invoke o (.own k) then
        let d := match p.fields with
          | .data .. => { locked with fields := .data none (some false) }
          | .accessor .. => locked
        definePropertyOrThrow o k d
  return true

def testIntegrityLevel (o : ObjectId) (level : Level) : Program Bool := do
  if ← isExtensible o then return false
  let keys ← invoke o .ownKeys
  for k in keys do
    if let some p ← invoke o (.own k) then
      if p.configurable then return false
      if level = .frozen then
        if let .data _ true := p.fields then return false
  return true

def enumerableOwnProperties (r : Realm) (o : ObjectId) (kind : Collections.IterKind) :
    Program (List Value) := do
  let mut out := []
  let keys ← invoke o .ownKeys
  for k in keys do
    if let .str s := k then
      if (← invoke o (.own k)).any Property.enumerable then
        match kind with
        | .key => out := .string s :: out
        | .value => out := (← get o k) :: out
        | .pair => out := .object (← createArrayFromList r [.string s, ← get o k]) :: out
  return out.reverse

def getOwnPropertyKeys (r : Realm) (v : Value) (symbols : Bool) : Program (List Value) := do
  let o ← toObject r v
  let keys ← invoke o .ownKeys
  return keys.filterMap fun k => match k with
    | .sym s => if symbols then some (.symbol s) else none
    | .str s => if symbols then none else some (.string s)

def objectDefineProperties (r : Realm) (o : ObjectId) (properties : Value) : Program Value := do
  let props ← toObject r properties
  let keys ← invoke props .ownKeys
  let mut descs := []
  for k in keys do
    if (← invoke props (.own k)).any Property.enumerable then
      let d ← toPropertyDescriptor r (← get props k)
      descs := (k,d) :: descs
  for (k,d) in descs.reverse do definePropertyOrThrow o k d
  return .object o

end Ecma262.Runtime
