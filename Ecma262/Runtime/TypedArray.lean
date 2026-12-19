module

public import Ecma262.Runtime.TypedArrayIds
public import Ecma262.Runtime.ArrayBuffer

@[expose] public section

namespace Ecma262.Runtime

def typedArraySlots (obj : ObjectId) : Program TypedArraySlots := do
  let some view := (← read obj).typedArray | .raise .typeError
  return view

def makeTypedArrayWithBufferWitnessRecord (obj : ObjectId) (order : Memory.Order := .sc) :
    Program TypedWitness := do
  let view ← typedArraySlots obj
  let b ← bufferSlots view.buffer
  if b.detached then return ⟨obj,view,none⟩
  return ⟨obj,view,some (← arrayBufferByteLength view.buffer order)⟩

def validateTypedArrayBounds (obj : ObjectId) (order : Memory.Order := .sc) :
    Program TypedWitness := do
  let w ← makeTypedArrayWithBufferWitnessRecord obj order
  if w.outOfBounds then return ← .raise .typeError
  return w

def validateTypedArray (v : Value) (order : Memory.Order := .sc) : Program TypedWitness := do
  validateTypedArrayBounds (← requireObject v) order

def isTypedArrayFixedLength (obj : ObjectId) : Program Bool := do
  let view ← typedArraySlots obj
  if view.arrayLength.isNone then return false
  return typedArrayFixed view (← bufferSlots view.buffer)

def isValidIntegerIndex (obj : ObjectId) (index : Number) : Program Bool := do
  let view ← typedArraySlots obj
  if (← bufferSlots view.buffer).detached then return false
  let some i := typedIndex index | return false
  let w ← makeTypedArrayWithBufferWitnessRecord obj .unordered
  return !w.outOfBounds && i < w.length

def typedArrayGetElement (obj : ObjectId) (index : Number) : Program Value := do
  unless ← isValidIntegerIndex obj index do return .undefined
  let view ← typedArraySlots obj
  let pos := typedPosition view index.intForBits.toNat
  return typedValue (← getValueFromBuffer view.buffer pos view.element true .unordered)

/-- Conversion can invoke user code, including a resize or detachment.
Validity is checked afterwards, even for an initially invalid index. -/
def typedArraySetElement (r : Realm) (obj : ObjectId) (index : Number) (v : Value) :
    Program Unit := do
  let view ← typedArraySlots obj
  let numeric ← typedArrayConvert r view.element v
  if ← isValidIntegerIndex obj index then
    let pos := typedPosition view index.intForBits.toNat
    setValueInBuffer view.buffer pos view.element numeric true .unordered

def typedArrayKey (r : Realm) : Key → Program (Option Number)
  | .str s => interpret (canonicalNumericIndexString r.options s)
  | .sym _ => return none

def typedPrevent (obj : ObjectId) (c : Cell) : Program Bool := do
  unless ← isTypedArrayFixedLength obj do return false
  saveChange obj c (true,c.base.preventExtensions)

def typedOwn (r : Realm) (obj : ObjectId) (c : Cell) (k : Key) : Program (Option Property) := do
  let some idx ← typedArrayKey r k | return c.base.own k
  let v ← typedArrayGetElement obj idx
  if v = .undefined then return none
  return some ⟨.data v true,true,true⟩

def typedHas (r : Realm) (obj : ObjectId) (k : Key) : Program Bool := do
  let some idx ← typedArrayKey r k | ordinaryHas obj k
  isValidIntegerIndex obj idx

def typedDefine (r : Realm) (obj : ObjectId) (c : Cell) (k : Key) (d : Descriptor) :
    Program Bool := do
  let some idx ← typedArrayKey r k | saveChange obj c (c.base.defineOwnProperty k d)
  unless ← isValidIntegerIndex obj idx do return false
  unless typedPropertyAllowed d do return false
  if let .data (some v) _ := d.fields then typedArraySetElement r obj idx v
  return true

def typedGet (r : Realm) (obj : ObjectId) (k : Key) (recv : Value) : Program Value := do
  let some idx ← typedArrayKey r k | ordinaryGet obj k recv
  typedArrayGetElement obj idx

def typedSet (r : Realm) (obj : ObjectId) (k : Key) (value recv : Value) : Program Bool := do
  if let some idx ← typedArrayKey r k then
    if recv = .object obj then
      typedArraySetElement r obj idx value
      return true
    unless ← isValidIntegerIndex obj idx do return true
  ordinarySet obj k value recv

def typedDelete (r : Realm) (obj : ObjectId) (c : Cell) (k : Key) : Program Bool := do
  let some idx ← typedArrayKey r k | saveChange obj c (c.base.delete k)
  return !(← isValidIntegerIndex obj idx)

def typedOwnKeys (r : Realm) (obj : ObjectId) (c : Cell) : Program (List Key) := do
  let w ← makeTypedArrayWithBufferWitnessRecord obj .sc
  let mut keys := []
  unless w.outOfBounds do
    for i in [:w.length] do keys := (← indexKey i) :: keys
  for k in c.base.order do
    if let .str _ := k then
      unless (← typedArrayKey r k).any integerIndex do keys := k :: keys
  for k in c.base.order do
    if let .sym _ := k then keys := k :: keys
  return keys.reverse

def typedArrayBody (r : Realm) (obj : ObjectId) (c : Cell) : Method α → Option (Program α)
  | .prevent => some (typedPrevent obj c)
  | .own k => some (typedOwn r obj c k)
  | .has k => some (typedHas r obj k)
  | .defineOwn k d => some (typedDefine r obj c k d)
  | .get k recv => some (typedGet r obj k recv)
  | .set k v recv => some (typedSet r obj k v recv)
  | .delete k => some (typedDelete r obj c k)
  | .ownKeys => some (typedOwnKeys r obj c)
  | m => ordinaryBody obj c m

def typedArrayCreateFromConstructor (ctor : ObjectId) (args : List Value) : Program ObjectId := do
  let obj ← construct ctor args
  let w ← validateTypedArray (.object obj) .sc
  if let [.number n] := args then
    if numericLess (.bigint w.length) (.number n) == some true then return ← .raise .typeError
  return obj

def typedArrayCreateSameType (r : Realm) (exemplar : ObjectId) (length : Nat) :
    Program ObjectId := do
  let ctor := r.typedConstructor (← typedArraySlots exemplar).element
  typedArrayCreateFromConstructor ctor [.number (Number.ofInt length)]

def typedArraySpeciesCreate (r : Realm) (exemplar : ObjectId) (args : List Value) :
    Program ObjectId := do
  let original := (← typedArraySlots exemplar).element
  let ctor ← speciesConstructor r exemplar (r.typedConstructor original)
  let obj ← typedArrayCreateFromConstructor ctor args
  unless (← typedArraySlots obj).element.big == original.big do return ← .raise .typeError
  return obj

/-- Allocation is private until the viewed buffer is attached. -/
structure PendingTypedArray where
  obj : ObjectId
  element : Buffer.Element

def typedSizeNames := ["ByteLength","ByteOffset","ArrayLength"]

def typedSlotNames := ["ViewedArrayBuffer","TypedArrayName","ContentType"] ++ typedSizeNames

/-- TypedArrayCreate installs all eight overrides before setting the name.
The ordinary slots, including [[PrivateElements]], come from MakeBasicObject. -/
def typedArrayCreate (proto : ObjectId) : Cell :=
  {ordinaryWithSlots (some proto) typedSlotNames with flavor := .unbackedTypedArray}

/-- The element fixes both name and content type. Absence of the length
argument initializes all three size slots to zero. With a length argument
those slots are still undefined at the start of AllocateTypedArrayBuffer. -/
def pendingView (proto : ObjectId) (element : Buffer.Element) (withoutLength : Bool) : Cell :=
  {typedArrayCreate proto with
   pendingTyped := some element,
   undefinedSlots := "ViewedArrayBuffer" :: (if withoutLength then [] else typedSizeNames)}

def beginTypedArray (r : Realm) (element : Buffer.Element) (nt : ObjectId)
    (withoutLength : Bool := false) : Program PendingTypedArray := do
  let proto ← getPrototypeFromConstructor r nt (fun realm => realm.typedProto element)
  let obj ← alloc (pendingView proto element withoutLength)
  return ⟨obj,element⟩

def Cell.attachView (c : Cell) (view : TypedArraySlots) : Cell :=
  {c.initializeSlots typedSlotNames with
   pendingTyped := none, typedArray := some view,
   flavor := match c.flavor with
     | .unbackedTypedArray => .ordinary
     | other => other}

def attachTypedArray (obj : ObjectId) (view : TypedArraySlots) : Program Unit := do
  write obj ((← read obj).attachView view)

def allocateTypedArrayBuffer (r : Realm) (a : PendingTypedArray) (length : Nat) : Program Unit := do
  let buffer ← allocateArrayBuffer r r.arrayBufferConstructor (a.element.size * length)
  attachTypedArray a.obj (fixedTypedArray buffer a.element 0 length)

def allocateTypedArray (r : Realm) (element : Buffer.Element) (nt : ObjectId) (length : Nat) :
    Program ObjectId := do
  let a ← beginTypedArray r element nt
  allocateTypedArrayBuffer r a length
  return a.obj

def initializeTypedArrayFromTypedArray (r : Realm) (a : PendingTypedArray) (src : ObjectId) :
    Program Unit := do
  let source ← validateTypedArrayBounds src .sc
  let view := source.view
  let bytes := a.element.size * source.length
  let data ← if a.element == view.element then
      cloneArrayBuffer r view.buffer view.byteOffset bytes
    else do
      let buffer ← allocateArrayBuffer r r.arrayBufferConstructor bytes
      unless view.element.big == a.element.big do return ← .raise .typeError
      for i in [:source.length] do
        let value ← getValueFromBuffer view.buffer (typedPosition view i) view.element true .unordered
        setValueInBuffer buffer (i * a.element.size) a.element value true .unordered
      pure buffer
  attachTypedArray a.obj (fixedTypedArray data a.element 0 source.length)

def initializeTypedArrayFromArrayBuffer (r : Realm) (a : PendingTypedArray) (buffer : ObjectId)
    (byteOffset length : Value) : Program Unit := do
  let offset ← interpret (toIndex r.options byteOffset)
  if offset % a.element.size ≠ 0 then return ← .raise .rangeError
  let fixed := (← bufferSlots buffer).fixed
  let requested ← if length = .undefined then pure none else do
    pure (some (← interpret (toIndex r.options length)))
  if (← bufferSlots buffer).detached then return ← .raise .typeError
  let capacity ← arrayBufferByteLength buffer .sc
  let view ← Program.fromResult (typedArrayLayout buffer a.element fixed capacity offset requested)
  attachTypedArray a.obj view

def initializeTypedArrayFromElements (r : Realm) (a : PendingTypedArray) (source : ObjectId) :
    Program Unit := do
  let method ← getMethod r (.object source) (.sym r.iteratorSymbol)
  if let some f := method then
    let items ← (← getIteratorFromMethod (.object source) f).toList r
    allocateTypedArrayBuffer r a items.length
    for (item,i) in items.zipIdx do typedArraySetElement r a.obj (Number.ofInt i) item
  else
    let len ← lengthOfArrayLike r source
    allocateTypedArrayBuffer r a len
    for i in [:len] do
      let value ← get source (← indexKey i)
      typedArraySetElement r a.obj (Number.ofInt i) value

def typedArrayConstructor (r : Realm) (element : Option Buffer.Element) (nt : Option ObjectId)
    (args : List Value) : Program ObjectId := do
  let some e := element | .raise .typeError
  let some target := nt | .raise .typeError
  match args with
  | [] => allocateTypedArray r e target 0
  | .object src :: _ =>
    let a ← beginTypedArray r e target true
    let source ← read src
    if source.typedArray.isSome then initializeTypedArrayFromTypedArray r a src
    else if source.buffer.isSome then
      initializeTypedArrayFromArrayBuffer r a src (argument args 1) (argument args 2)
    else initializeTypedArrayFromElements r a src
    return a.obj
  | first :: _ =>
    allocateTypedArray r e target (← interpret (toIndex r.options first))

end Ecma262.Runtime
