module

public import Ecma262.Runtime.InternalSlots

@[expose] public section

namespace Ecma262.Runtime
def isCallable : Value → Program Bool
  | .object o => do return (← read o).callable
  | _ => return false
def isConstructor : Value → Program Bool
  | .object o => do return (← read o).constructor
  | _ => return false
def isArray : Value → Program Bool
  | .object o => invoke o .isArray
  | _ => return false

def ordinaryObjectCreate (prototype : Option ObjectId) : Program ObjectId :=
  ordinaryObjectCreateWithSlots prototype []

def stringCreate (s : JSString) (proto : Option ObjectId) : Program ObjectId :=
  let len : Property := ⟨.data (.number (Number.ofInt s.val.length)) false,false,false⟩
  alloc { base := (Ordinary.create proto).put lengthKey len, flavor := .string s }

def toObject (r : Realm) (v : Value) : Program ObjectId :=
  let box := fun proto payload =>
    alloc { base := Ordinary.create (some proto), primitive := some payload }
  match v with
  | .undefined | .null => .raise .typeError
  | .object o => .done o
  | .number n => box r.numberProto (.number n)
  | .string s => stringCreate s (some r.stringProto)
  | .boolean b => box r.booleanProto (.boolean b)
  | .bigint z => box r.bigintProto (.bigint z)
  | .symbol s => box r.symbolProto (.symbol s)

def get (o : ObjectId) (k : Key) := invoke o (.get k (.object o))
def getV (r : Realm) (v : Value) (k : Key) : Program Value := do
  invoke (← toObject r v) (.get k v)
def set (o : ObjectId) (k : Key) (v : Value) (strict : Bool) : Program Unit := do
  let success ← invoke o (.set k v (.object o))
  if !success && strict then .raise .typeError

def checkSuccess (p : Program Bool) : Program Unit := do
  unless ← p do .raise .typeError

def definePropertyOrThrow (o : ObjectId) (k : Key) (d : Descriptor) :=
  checkSuccess (invoke o (.defineOwn k d))
def deletePropertyOrThrow (o : ObjectId) (k : Key) :=
  checkSuccess (invoke o (.delete k))
def dataDescriptor (v : Value) (enumerable : Bool := true) : Descriptor :=
  ⟨.data (some v) (some true),some enumerable,some true⟩
def createDataProperty (o : ObjectId) (k : Key) (v : Value) :=
  invoke o (.defineOwn k (dataDescriptor v))
def createDataPropertyOrThrow (o : ObjectId) (k : Key) (v : Value) :=
  checkSuccess (createDataProperty o k v)
def createNonEnumerableDataPropertyOrThrow (o : ObjectId) (k : Key) (v : Value) :=
  definePropertyOrThrow o k (dataDescriptor v false)

def hasProperty (o : ObjectId) (k : Key) := invoke o (.has k)
def hasOwnProperty (o : ObjectId) (k : Key) : Program Bool := do
  return (← invoke o (.own k)).isSome
def isExtensible (o : ObjectId) := invoke o .extensible

def getMethod (r : Realm) (v : Value) (k : Key) : Program (Option ObjectId) := do
  match ← getV r v k with
  | .null | .undefined => return none
  | .object f => if (← read f).callable then return some f else .raise .typeError
  | _ => .raise .typeError

def call (v thisValue : Value) (args : List Value := []) : Program Value := do
  let .object f := v | .raise .typeError
  unless (← read f).callable do .raise .typeError
  invoke f (.call thisValue args)
def construct (ctor : ObjectId) (args : List Value := []) (newTarget : Option ObjectId := none) :=
  invoke ctor (.construct args (newTarget.getD ctor))

def isRegExp (r : Realm) (v : Value) : Program Bool := do
  let .object o := v | return false
  let matcher ← get o (.sym r.matchSymbol)
  if matcher ≠ .undefined then return matcher.toBoolean r.options.web
  return (← read o).regExpMatcher

/-- Interpret the conversion algebra with the same heap effects as [[Get]]
and [[Call]]. A throw from either operation bypasses its continuation. -/
def interpret (e : Eval α) : Program α :=
  match e with
  | .done a => .done a
  | .raise err => .raise err
  | .get o key k => do interpret (k (← get o key))
  | .callable o k => do interpret (k (← read o).callable)
  | .call f recv args k => do interpret (k (← invoke f (.call recv args)))
  | .format n k => do interpret (k (← Program.issue (.format n decimal)))
  | .bigText z k => do interpret (k (← Program.issue (.bigText z decimal)))

def ordinarySetPrototypeOf (o : ObjectId) (c : Cell) (p : Option ObjectId) : Program Bool := do
  if c.base.prototype = p then return true
  if !c.base.extensible then return false
  if let some parent := p then
    if ← invoke parent (.protoCycle o) then return false
  write o { c with base := { c.base with prototype := p } }
  return true

def protoCycle (o : ObjectId) (c : Cell) (target : ObjectId) : Program Bool := do
  if o = target then return true
  if let .proxy _ := c.flavor then return false
  match c.base.prototype with
  | none => return false
  | some p => invoke p (.protoCycle target)

def ordinaryHas (o : ObjectId) (k : Key) : Program Bool := do
  if ← hasOwnProperty o k then return true
  match ← invoke o .getProto with
  | none => return false
  | some p => invoke p (.has k)

def ordinaryGet (o : ObjectId) (k : Key) (receiver : Value) : Program Value := do
  match ← invoke o (.own k) with
  | none =>
    match ← invoke o .getProto with
    | none => return .undefined
    | some p => invoke p (.get k receiver)
  | some prop =>
    match prop.fields with
    | .data v _ => return v
    | .accessor none _ => return .undefined
    | .accessor (some f) _ => call (.object f) receiver

def ordinarySetWithOwnDescriptor (o : ObjectId) (k : Key) (v receiver : Value)
    (own : Option Property) : Program Bool := do
  if own.isNone then
    if let some p ← invoke o .getProto then return ← invoke p (.set k v receiver)
  let desc := own.getD ⟨.data .undefined true,true,true⟩
  match desc.fields with
  | .data _ false | .accessor _ none => return false
  | .accessor _ (some setter) =>
    let _ ← call (.object setter) receiver [v]
    return true
  | .data _ true =>
    let .object target := receiver | return false
    match ← invoke target (.own k) with
    | none => createDataProperty target k v
    | some ⟨.data _ true,_,_⟩ => invoke target (.defineOwn k { fields := .data (some v) none })
    | _ => return false

def ordinarySet (o : ObjectId) (k : Key) (v receiver : Value) : Program Bool := do
  ordinarySetWithOwnDescriptor o k v receiver (← invoke o (.own k))

def saveChange (o : ObjectId) (c : Cell) (change : Bool × Ordinary) : Program Bool := do
  if change.1 then write o { c with base := change.2 }
  return change.1

def ordinaryBody (o : ObjectId) (c : Cell) : Method α → Option (Program α)
  | .getProto => some (.done c.base.prototype)
  | .setProto p => some (ordinarySetPrototypeOf o c p)
  | .extensible => some (.done c.base.extensible)
  | .prevent => some (saveChange o c (true,c.base.preventExtensions))
  | .own k => some (.done (c.base.own k))
  | .defineOwn k d => some (saveChange o c (c.base.defineOwnProperty k d))
  | .has k => some (ordinaryHas o k)
  | .get k receiver => some (ordinaryGet o k receiver)
  | .set k v receiver => some (ordinarySet o k v receiver)
  | .delete k => some (saveChange o c (c.base.delete k))
  | .ownKeys => some (.done c.base.ownPropertyKeys)
  | .isArray => some (.done false)
  | .protoCycle target => some (protoCycle o c target)
  | .call .. | .construct .. => none

def boundBody (o : ObjectId) (c : Cell) (target : ObjectId) (boundThis : Value)
    (before : List Value) : Method α → Option (Program α)
  | .call _ args => some (call (.object target) boundThis (before ++ args))
  | .construct args nt =>
    if c.constructor then
      some (construct target (before ++ args) (some (if nt = o then target else nt)))
    else none
  | m => ordinaryBody o c m

def basic : Dispatch where
  body := fun _ o c m => match c.flavor with
    | .ordinary => ordinaryBody o c m
    | .bound f v args => boundBody o c f v args m
    | _ => none

end Ecma262.Runtime
