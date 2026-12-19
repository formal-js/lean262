module

public import Ecma262.Runtime.Exotic

@[expose] public section

namespace Ecma262.Runtime

def literalUnits (s : String) : Units :=
  s.toList.flatMap fun c => UTF16.encode ⟨c.toNat, by
    have h := c.valid
    unfold UInt32.isValidChar Nat.isValidChar at h
    change c.val.toNat < 1114112
    omega⟩
def lit (s : String) (h : (literalUnits s).length < 2^53 := by decide) : JSString :=
  ⟨literalUnits s,h⟩
def key (s : String) (h : (literalUnits s).length < 2^53 := by decide) := Key.str (lit s h)
def keyValue : Key → Value
  | .str s => .string s
  | .sym s => .symbol s

def asKey : Value → Program Key
  | .string s => .done (.str s)
  | .symbol s => .done (.sym s)
  | _ => .raise .typeError

def protoValue : Option ObjectId → Value
  | some o => .object o
  | none => .null

def asProto : Value → Program (Option ObjectId)
  | .object o => .done (some o)
  | .null => .done none
  | _ => .raise .typeError

def accessorValue : Accessor → Value
  | some f => .object f
  | none => .undefined

def fullDescriptor (p : Property) : Descriptor :=
  let fields := match p.fields with
    | .data v w => Changes.data (some v) (some w)
    | .accessor g s => Changes.accessor (some g) (some s)
  ⟨fields,some p.enumerable,some p.configurable⟩

theorem full_complete (p : Property) : (fullDescriptor p).complete = p := by
  obtain ⟨f,e,c⟩ := p
  cases f <;> rfl

def fromPropertyDescriptor (r : Realm) (desc : Option Descriptor) : Program Value := do
  let some d := desc | return .undefined
  let o ← ordinaryObjectCreate (some r.objectProto)
  match d.fields with
  | .data value writable =>
    if let some v := value then createDataPropertyOrThrow o (key "value") v
    if let some b := writable then createDataPropertyOrThrow o (key "writable") (.boolean b)
  | .accessor getter setter =>
    if let some g := getter then createDataPropertyOrThrow o (key "get") (accessorValue g)
    if let some s := setter then createDataPropertyOrThrow o (key "set") (accessorValue s)
  if let some b := d.enumerable then createDataPropertyOrThrow o (key "enumerable") (.boolean b)
  if let some b := d.configurable then createDataPropertyOrThrow o (key "configurable") (.boolean b)
  return .object o

def optionalField (o : ObjectId) (k : Key) : Program (Option Value) := do
  if ← hasProperty o k then return some (← get o k)
  return none

def optionalAccessor (o : ObjectId) (k : Key) : Program (Option Accessor) := do
  match ← optionalField o k with
  | none => return none
  | some .undefined => return some none
  | some (.object f) =>
    if (← read f).callable then return some (some f)
    .raise .typeError
  | _ => .raise .typeError

def toPropertyDescriptor (r : Realm) (v : Value) : Program Descriptor := do
  let .object o := v | .raise .typeError
  let toBool := Value.toBoolean r.options.web
  let enumerable := (← optionalField o (key "enumerable")).map toBool
  let configurable := (← optionalField o (key "configurable")).map toBool
  let value ← optionalField o (key "value")
  let writable := (← optionalField o (key "writable")).map toBool
  let getter ← optionalAccessor o (key "get")
  let setter ← optionalAccessor o (key "set")
  if getter.isSome || setter.isSome then
    if value.isSome || writable.isSome then return ← .raise .typeError
    return ⟨.accessor getter setter,enumerable,configurable⟩
  return ⟨.data value writable,enumerable,configurable⟩

def lengthOfArrayLike (r : Realm) (obj : ObjectId) : Program Nat := do
  let v ← get obj lengthKey
  return (← interpret (toLength r.options v)).intForBits.toNat

def createListFromArrayLike (r : Realm) (v : Value) (check : Value → Program α) :
    Program (List α) := do
  let .object o := v | .raise .typeError
  let n ← lengthOfArrayLike r o
  (List.range n).mapM fun i => do check (← get o (← indexKey i))

end Ecma262.Runtime
