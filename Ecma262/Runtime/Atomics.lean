module

public import Ecma262.Runtime.TypedArray

@[expose] public section

namespace Ecma262.Runtime
open Buffer
open Memory (Bytes)

def validateIntegerTypedArray (v : Value) (waitable : Bool) : Program TypedWitness := do
  let w ← validateTypedArray v .unordered
  let t := w.view.element
  unless t.noTear true do return ← .raise .typeError
  if waitable && t != .i32 && t != .i64 then return ← .raise .typeError
  return w

def validateAtomicAccess (r : Realm) (w : TypedWitness) (index : Value) : Program Nat := do
  let i ← interpret (toIndex r.options index)
  if i ≥ w.length then return ← .raise .rangeError
  return typedPosition w.view i

structure AtomicAccess where
  obj : ObjectId
  view : TypedArraySlots
  index : Nat

def validateAtomicAccessOnIntegerTypedArray (r : Realm) (v index : Value) : Program AtomicAccess := do
  let w ← validateIntegerTypedArray v false
  return ⟨w.obj,w.view,← validateAtomicAccess r w index⟩

def revalidateAtomicAccess (a : AtomicAccess) : Program Unit := do
  let w ← validateTypedArrayBounds a.obj .unordered
  let n ← required w.cached
  if a.index + a.view.element.size > n then return ← .raise .rangeError

def atomicCoercion (r : Realm) (t : Element) (v : Value) : Program Numeric := do
  if t.big then return .bigint (← interpret (toBigInt r.options v))
  match ← interpret (toIntegerOrInfinity r.options v) with
  | .inf sign => return .number (.inf sign)
  | .finite z => return .number (.ofInt z)

def atomicReadModifyWrite (r : Realm) (v index value : Value)
    (modifier : Element → AgentSettings → ModifyBytes) : Program Value := do
  let a ← validateAtomicAccessOnIntegerTypedArray r v index
  let t := a.view.element
  let coerced ← atomicCoercion r t value
  revalidateAtomicAccess a
  let op := modifier t (← agentSettings)
  return typedValue (← getModifySetValueInBuffer a.view.buffer a.index t coerced op)

def atomicBits (op : BitOp) : ModifyBytes := fun x y =>
  if h : x.length = y.length then byteListBitwiseOp op x y h else []

/-- The modifier is used only with two same-sized payloads of the supplied type.
Converting the operands to Number before arithmetic matters for 32-bit arrays. -/
def atomicArithmetic (sub : Bool) (t : Element) (agent : AgentSettings) : ModifyBytes :=
  fun x y =>
  if hx : x.length = t.size then
    if hy : y.length = t.size then
      let le := agent.littleEndian
      let a := rawBytesToNumeric t x le hx
      let b := rawBytesToNumeric t y le hy
      match a, b with
      | .number m, .number n =>
        if h : t.big = false then
          numericToRawBytes agent.nan 0 t (.number (if sub then m.subtract n else m.add n)) le h
        else []
      | .bigint m, .bigint n =>
        if h : t.big = true then
          numericToRawBytes agent.nan 0 t
            (.bigint (if sub then BigInt.subtract m n else BigInt.add m n)) le h
        else []
      | _, _ => []
    else []
  else []

theorem decoded_compatible (t : Element) (bs : Bytes) (le : Bool) (h : bs.length = t.size) :
    t.compatible (rawBytesToNumeric t bs le h) := by
  cases t <;> rfl

theorem atomicArithmetic_size (sub : Bool) (t : Element) (agent : AgentSettings)
    (x y : Bytes) (hx : x.length = t.size) (hy : y.length = t.size) :
    (atomicArithmetic sub t agent x y).length = t.size := by
  have a := decoded_compatible t x agent.littleEndian hx
  have b := decoded_compatible t y agent.littleEndian hy
  simp only [atomicArithmetic, dite_eq_left hx, dite_eq_left hy]
  cases ex : rawBytesToNumeric t x agent.littleEndian hx <;>
    cases ey : rawBytesToNumeric t y agent.littleEndian hy <;>
    simp only [ex,ey,Element.compatible] at a b <;>
    first | (simp only [a,dite_eq_left]; apply raw_size) | grind

theorem atomicBits_size (op : BitOp) (x y : Bytes) (h : x.length = y.length) :
    (atomicBits op x y).length = x.length := by
  simp [atomicBits,h,byteListBitwiseOp]

/-- Resolve the block captured before coercion. A resize can replace it even
when the same byte index is still valid after the second bounds check. -/
def compareExchangeLocal (o : ObjectId) (generation i size : Nat)
    (expected replacement : Bytes) : Program Bytes := do
  let s ← bufferSlots o
  let current := generation = s.retired.length
  let bytes ← if current then do
      let .packed xs ← required s.data | required none
      pure xs.view
    else required s.retired[generation]?
  let observed := (bytes.drop i).take size
  if byteListEqual observed expected then
    let changed := replaceBytes bytes i replacement
    if current then setBufferSlots o {s with data := some (.localBytes changed)}
    else setBufferSlots o {s with retired := s.retired.set generation changed}
  return observed

def atomicCompareExchange (r : Realm) (v index expected replacement : Value) : Program Value := do
  let a ← validateAtomicAccessOnIntegerTypedArray r v index
  let t := a.view.element
  let initial ← bufferSlots a.view.buffer
  let x ← atomicCoercion r t expected
  let y ← atomicCoercion r t replacement
  revalidateAtomicAccess a
  let agent ← agentSettings
  let e ← encodeElement agent t x agent.littleEndian
  let rpl ← encodeElement agent t y agent.littleEndian
  let block ← required initial.data
  let raw ← match block with
    | .shared .. => atomicCompareExchangeInSharedBlock block a.index t.size e rpl
    | .packed _ => compareExchangeLocal a.view.buffer initial.retired.length a.index t.size e rpl
  return typedValue (← decodeElement t raw agent.littleEndian)

def atomicLoad (r : Realm) (v index : Value) : Program Value := do
  let a ← validateAtomicAccessOnIntegerTypedArray r v index
  revalidateAtomicAccess a
  return typedValue (← getValueFromBuffer a.view.buffer a.index a.view.element true .sc)

def atomicStore (r : Realm) (v index value : Value) : Program Value := do
  let a ← validateAtomicAccessOnIntegerTypedArray r v index
  let coerced ← atomicCoercion r a.view.element value
  revalidateAtomicAccess a
  setValueInBuffer a.view.buffer a.index a.view.element coerced true .sc
  return typedValue coerced

def isLockFree (agent : AgentSettings) : Extended → Bool
  | .finite 1 => agent.lockFree1
  | .finite 2 => agent.lockFree2
  | .finite 4 => true
  | .finite 8 => agent.lockFree8
  | _ => false

def atomicMethod (r : Realm) (op : AtomicMethod) (args : List Value) : Program Value := do
  let v := argument args 0
  let i := argument args 1
  let val := argument args 2
  match op with
  | .add => atomicReadModifyWrite r v i val (atomicArithmetic false)
  | .and => atomicReadModifyWrite r v i val (fun _ _ => atomicBits .and)
  | .compareExchange => atomicCompareExchange r v i val (argument args 3)
  | .exchange => atomicReadModifyWrite r v i val (fun _ _ _ y => y)
  | .isLockFree =>
    let size ← interpret (toIntegerOrInfinity r.options v)
    return .boolean (isLockFree (← agentSettings) size)
  | .load => atomicLoad r v i
  | .or => atomicReadModifyWrite r v i val (fun _ _ => atomicBits .or)
  | .pause =>
    Program.issue .pause
    return .undefined
  | .store => atomicStore r v i val
  | .sub => atomicReadModifyWrite r v i val (atomicArithmetic true)
  | .xor => atomicReadModifyWrite r v i val (fun _ _ => atomicBits .xor)

def atomicMethods : List (JSString × Nat × AtomicMethod) :=
  [(lit "add",3,.add),(lit "and",3,.and),(lit "compareExchange",4,.compareExchange),
   (lit "exchange",3,.exchange),(lit "isLockFree",1,.isLockFree),(lit "load",2,.load),
   (lit "or",3,.or),(lit "pause",0,.pause),(lit "store",3,.store),(lit "sub",3,.sub),
   (lit "xor",3,.xor)]

end Ecma262.Runtime
