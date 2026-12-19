module

public import Ecma262.Runtime.Reflect

@[expose] public section

namespace Ecma262.Runtime

def buildString (us : Units) : Program JSString := .issue (.string us)

def getFunctionRealm (r : Realm) (fn : ObjectId) : Program Realm :=
  Program.repeatFrom fn fun f => do
    let c ← read f
    if let some realm := c.realm then return .inr realm
    match c.flavor with
    | .bound target _ _ => return .inl target
    | .proxy pair => return .inl (← validateNonRevokedProxy pair).1
    | _ => return .inr r

def getPrototypeFromConstructor (r : Realm) (ctor : ObjectId) (fallback : Realm → ObjectId) :
    Program ObjectId := do
  if let .object proto ← get ctor (key "prototype") then return proto
  return fallback (← getFunctionRealm r ctor)

/-- Every requested slot is already present, with value undefined, at
allocation. A typed assignment retires only the corresponding marker. -/
def ordinaryCreateFromConstructor (r : Realm) (ctor : ObjectId) (fallback : Realm → ObjectId)
    (slots : List String := []) : Program ObjectId := do
  ordinaryObjectCreateWithSlots (some (← getPrototypeFromConstructor r ctor fallback)) slots

def Cell.initializeSlots (c : Cell) (names : List String) : Cell :=
  {c with undefinedSlots := c.undefinedSlots.filter (fun name => !names.contains name)}

def speciesConstructor (r : Realm) (obj fallback : ObjectId) : Program ObjectId := do
  let ctor ← get obj (key "constructor")
  if ctor = .undefined then return fallback
  let f ← requireObject ctor
  let species ← get f (.sym r.speciesSymbol)
  if species = .undefined ∨ species = .null then return fallback
  unless ← isConstructor species do return ← .raise .typeError
  requireObject species

def arraySpeciesCreate (r : Realm) (o : ObjectId) (n : Nat) : Program ObjectId := do
  unless ← isArray (.object o) do return ← arrayCreate r n
  let mut ctor ← get o (key "constructor")
  if ← isConstructor ctor then
    let realm ← getFunctionRealm r (← requireObject ctor)
    if realm.identity ≠ r.identity ∧ ctor = .object realm.arrayConstructor then ctor := .undefined
  if let .object f := ctor then
    ctor ← get f (.sym r.speciesSymbol)
    if ctor = .null then ctor := .undefined
  if ctor = .undefined then return ← arrayCreate r n
  unless ← isConstructor ctor do return ← .raise .typeError
  construct (← requireObject ctor) [.number (Number.ofInt n)]

def copyEnumerable (r : Realm) (source : Value) (excluded : List Key)
    (put : Key → Value → Program Unit) : Program Unit := do
  if source = .null ∨ source = .undefined then return ()
  let src ← toObject r source
  let keys ← invoke src .ownKeys
  for k in keys do
    if k ∉ excluded then
      if (← invoke src (.own k)).any Property.enumerable then put k (← get src k)

def copyDataProperties (r : Realm) (target : ObjectId) (source : Value) (excluded : List Key) :=
  copyEnumerable r source excluded (createDataPropertyOrThrow target)

def prototypeContains (value target : ObjectId) : Program Bool :=
  Program.repeatFrom value fun o => do
    match ← invoke o .getProto with
    | none => return .inr false
    | some p => return if p = target then .inr true else .inl p

/-- A bound function restarts InstanceofOperator with its target, including
the target's own Symbol.hasInstance lookup. -/
def instanceLoop (r : Realm) (ctor instanceValue : Value) (custom : Bool) : Program Bool :=
  Program.repeatFrom (ctor,custom) fun (current, consult) => do
    if consult then
      let _ ← requireObject current
      if let some method ← getMethod r current (.sym r.hasInstanceSymbol) then
        let answer ← call (.object method) current [instanceValue]
        return .inr (answer.toBoolean r.options.web)
    unless ← isCallable current do
      if consult then return ← .raise .typeError
      return .inr false
    let fn ← requireObject current
    if let .bound target _ _ := (← read fn).flavor then return .inl (.object target,true)
    let .object obj := instanceValue | return .inr false
    let proto ← requireObject (← get fn (key "prototype"))
    return .inr (← prototypeContains obj proto)

def ordinaryHasInstance (r : Realm) (ctor value : Value) := instanceLoop r ctor value false
def instanceOfOperator (r : Realm) (value ctor : Value) := instanceLoop r ctor value true

namespace ObjectFn
def constructor (r : Realm) (active : ObjectId) (nt : Option ObjectId) (value : Value) :
    Program Value := do
  if let some target := nt then
    if target ≠ active then return .object (← ordinaryCreateFromConstructor r target Realm.objectProto)
  if value = .undefined ∨ value = .null then return .object (← ordinaryObjectCreate (some r.objectProto))
  return .object (← toObject r value)

def assign (r : Realm) (target : Value) (sources : List Value) : Program Value := do
  let o ← toObject r target
  for v in sources do copyEnumerable r v [] (fun k x => set o k x true)
  return .object o

def create (r : Realm) (proto properties : Value) : Program Value := do
  let o ← ordinaryObjectCreate (← asProto proto)
  if properties = .undefined then return .object o
  objectDefineProperties r o properties

def defineProperties (r : Realm) (v properties : Value) : Program Value := do
  objectDefineProperties r (← requireObject v) properties

def defineProperty (r : Realm) (v name attrs : Value) : Program Value := do
  let o ← requireObject v
  let k ← propertyKey r name
  let d ← toPropertyDescriptor r attrs
  definePropertyOrThrow o k d
  return v

def getOwnPropertyDescriptor (r : Realm) (v name : Value) : Program Value := do
  let o ← toObject r v
  descriptorObject r o (← propertyKey r name)

def getOwnPropertyDescriptors (r : Realm) (v : Value) : Program Value := do
  let o ← toObject r v
  let keys ← invoke o .ownKeys
  let result ← ordinaryObjectCreate (some r.objectProto)
  for k in keys do
    let d ← descriptorObject r o k
    if d ≠ .undefined then createDataPropertyOrThrow result k d
  return .object result

def listKeys (symbols : Bool) (r : Realm) (v : Value) : Program Value := do
  return .object (← createArrayFromList r (← getOwnPropertyKeys r v symbols))

def getPrototypeOf (r : Realm) (v : Value) : Program Value := do
  return protoValue (← invoke (← toObject r v) .getProto)

def hasOwn (r : Realm) (v name : Value) : Program Value := do
  let o ← toObject r v
  return .boolean (← hasOwnProperty o (← propertyKey r name))

def same (a b : Value) := Value.boolean (a.sameValue b)
def extensible (v : Value) : Program Value := do
  let .object o := v | return .boolean false
  return .boolean (← isExtensible o)

def test (level : Level) (v : Value) : Program Value := do
  let .object o := v | return .boolean true
  return .boolean (← testIntegrityLevel o level)

def restrict (level : Level) (v : Value) : Program Value := do
  let .object o := v | return v
  checkSuccess (setIntegrityLevel o level)
  return v

def preventExtensions (v : Value) : Program Value := do
  let .object o := v | return v
  checkSuccess (invoke o .prevent)
  return v

def setPrototypeOf (v proto : Value) : Program Value := do
  Program.fromResult v.requireObjectCoercible
  let p ← asProto proto
  if let .object o := v then checkSuccess (invoke o (.setProto p))
  return v

def enumerate (kind : Collections.IterKind) (r : Realm) (v : Value) : Program Value := do
  let o ← toObject r v
  let entries ← enumerableOwnProperties r o kind
  return .object (← createArrayFromList r entries)
end ObjectFn

namespace ObjectProto
def hasOwn (r : Realm) (thisArg v : Value) : Program Value := do
  let k ← propertyKey r v
  return .boolean (← hasOwnProperty (← toObject r thisArg) k)

def isPrototypeOf (r : Realm) (thisArg v : Value) : Program Value := do
  let .object obj := v | return .boolean false
  return .boolean (← prototypeContains obj (← toObject r thisArg))

def propertyIsEnumerable (r : Realm) (thisArg v : Value) : Program Value := do
  let k ← propertyKey r v
  let o ← toObject r thisArg
  return .boolean ((← invoke o (.own k)).any Property.enumerable)

def localeString (r : Realm) (v : Value) := invokeValue r v toStringKey

def builtinTag (c : Cell) (array : Bool) : JSString := Id.run do
  if array then return lit "Array"
  if c.parameterMap || c.undefinedSlots.contains "ParameterMap" then return lit "Arguments"
  if c.callable then return lit "Function"
  if c.hasErrorData then return lit "Error"
  if let some (.boolean _) := c.primitive then return lit "Boolean"
  if c.undefinedSlots.contains "BooleanData" then return lit "Boolean"
  if let some (.number _) := c.primitive then return lit "Number"
  if c.undefinedSlots.contains "NumberData" then return lit "Number"
  if let .string _ := c.flavor then return lit "String"
  if c.undefinedSlots.contains "StringData" then return lit "String"
  if c.dateValue.isSome || c.undefinedSlots.contains "DateValue" then return lit "Date"
  if c.regExpMatcher then return lit "RegExp"
  return lit "Object"

def stringify (r : Realm) (v : Value) : Program Value := do
  if v = .undefined then return .string (lit "[object Undefined]")
  if v = .null then return .string (lit "[object Null]")
  let o ← toObject r v
  let array ← isArray (.object o)
  let fallback := builtinTag (← read o) array
  let tag ← get o (.sym r.tagSymbol)
  let label := match tag with | .string s => s | _ => fallback
  return .string (← buildString (literalUnits "[object " ++ label.val ++ [93]))

def valueOf (r : Realm) (v : Value) : Program Value := do return .object (← toObject r v)

def setProto (v proto : Value) : Program Value := do
  Program.fromResult v.requireObjectCoercible
  if proto.kind = .object ∨ proto = .null then
    if let .object o := v then checkSuccess (invoke o (.setProto (← asProto proto)))
  return .undefined

def legacyDefine (r : Realm) (getter : Bool) (v name fn : Value) : Program Value := do
  let o ← toObject r v
  unless ← isCallable fn do return ← .raise .typeError
  let f := some (some (← requireObject fn))
  let fields := if getter then Changes.accessor f none else Changes.accessor none f
  definePropertyOrThrow o (← propertyKey r name) ⟨fields,some true,some true⟩
  return .undefined

def legacyLookup (r : Realm) (getter : Bool) (v name : Value) : Program Value := do
  let o ← toObject r v
  let k ← propertyKey r name
  Program.repeatFrom o fun obj => do
    match ← invoke obj (.own k) with
    | some ⟨.accessor g s,_,_⟩ => return .inr (accessorValue (if getter then g else s))
    | some _ => return .inr .undefined
    | none =>
      match ← invoke obj .getProto with
      | none => return .inr .undefined
      | some p => return .inl p
end ObjectProto
end Ecma262.Runtime
