module

public import Ecma262.Runtime.Keyed

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime
open Buffer
open Memory (Bytes Order)

def agentSettings : Program AgentSettings := .issue .agent
def agentLittleEndian : Program Bool := return (← agentSettings).littleEndian

def bufferSlots (o : ObjectId) : Program BufferSlots := do
  required (← read o).buffer

def reserveBytes (n : Nat) (shared : Bool) : Program Unit := do
  unless ← Program.issue (.canAllocate n shared) do return ← .raise .rangeError

def createByteDataBlock (n : Nat) : Program DataBlock := do
  if n ≥ 2^53 then return ← .raise .rangeError
  reserveBytes n false
  return .localBytes (List.replicate n 0)

def createSharedByteDataBlock (n : Nat) : Program DataBlock := do
  reserveBytes n true
  let block ← Program.issue (.newSharedBlock n)
  for i in List.range n do
    Program.issue (.recordWrite ⟨block,i,1⟩ .init true [0])
  return .shared block n

def replaceBytes (bs : Bytes) (index : Nat) (payload : Bytes) : Bytes :=
  bs.take index ++ payload ++ bs.drop (index + payload.length)

private def assertRange (b : DataBlock) (i n : Nat) : Program Unit := do
  if i + n > b.size then return ← required none

/-- Local data are immutable in Lean, so the caller reinstalls the resulting block.
Shared copies interleave a read and a write at each index, in increasing order. -/
def copyDataBlockBytes (dst : DataBlock) (toIndex : Nat) (src : DataBlock)
    (fromIndex count : Nat) : Program DataBlock := do
  assertRange src fromIndex count
  assertRange dst toIndex count
  match src, dst with
  | .packed xs, .packed ys =>
    return .packed (ys.replace toIndex (xs.slice fromIndex count))
  | .packed _, .shared .. => required none
  | .shared b _, .packed ys =>
    let payload ← (List.range count).mapM fun i => do
      let bs ← Program.issue (.recordRead ⟨b,fromIndex+i,1⟩ false true)
      required bs.head?
    return .packed (ys.replace toIndex payload)
  | .shared b _, .shared c _ =>
    if b = c then return ← required none
    for i in List.range count do
      let bs ← Program.issue (.recordRead ⟨b,fromIndex+i,1⟩ false true)
      Program.issue (.recordWrite ⟨c,toIndex+i,1⟩ .unordered true bs)
    return dst

def isSeqCst : Order → Bool | .sc => true | _ => false

def getRawBytesFromSharedBlock (b : DataBlock) (i : Nat) (t : Element)
    (isTyped : Bool) (order : Order) : Program Bytes := do
  let .shared block _ := b | required none
  assertRange b i t.size
  let sc := isSeqCst order
  Program.issue (.recordRead ⟨block,i,t.size⟩ sc (isTyped && t.noTear sc))

def atomicCompareExchangeInSharedBlock (b : DataBlock) (i size : Nat)
    (expected replacement : Bytes) : Program Bytes := do
  let .shared block _ := b | required none
  assertRange b i size
  Program.issue (.compareExchange ⟨block,i,size⟩ expected replacement)

def decodeLength (bytes : Bytes) (little : Bool) : Program Nat := do
  if h : bytes.length = Element.u64.size then
    let .bigint n := rawBytesToNumeric .u64 bytes little h | required none
    return n.toNat
  else required none

def setSharedLength (b : DataBlock) (n : Nat) : Program Unit := do
  let .shared block 8 := b | required none
  let bs := encodeLength n (← agentLittleEndian)
  Program.issue (.recordWrite ⟨block,0,8⟩ .sc true bs)

def arrayBufferByteLength (o : ObjectId) (order : Order) : Program Nat := do
  let s ← bufferSlots o
  if s.growable then
    let block ← required s.byteLengthBlock
    let bs ← getRawBytesFromSharedBlock block 0 .u64 true order
    return ← decodeLength bs (← agentLittleEndian)
  if s.detached then return ← required none
  return s.byteLength

def decodeElement (t : Element) (bytes : Bytes) (little : Bool) : Program Numeric := do
  if h : bytes.length = t.size then return rawBytesToNumeric t bytes little h
  else required none

def encodeElement (agent : AgentSettings) (t : Element) (v : Numeric) (little : Bool) :
    Program Bytes := do
  match v with
  | .bigint z =>
    if h : t.big = true then return numericToRawBytes agent.nan 0 t (.bigint z) little h
    else required none
  | .number n =>
    if h : t.big = false then return numericToRawBytes agent.nan 0 t (.number n) little h
    else required none

def getValueFromBuffer (o : ObjectId) (index : Nat) (t : Element)
    (isTyped : Bool) (order : Order) (little : Option Bool := none) : Program Numeric := do
  let b ← required (← bufferSlots o).data
  let bytes ← match b with
    | .shared .. => getRawBytesFromSharedBlock b index t isTyped order
    | .packed xs => pure (xs.slice index t.size)
  let le ← match little with | some le => pure le | none => agentLittleEndian
  decodeElement t bytes le

private def storeLocal (o : ObjectId) (s : BufferSlots) (xs : LocalBytes)
    (index : Nat) (payload : Bytes) : Program Unit := do
  let updated := { s with data := some (.packed (xs.replace index payload)) }
  write o { ← read o with buffer := some updated }

def setValueInBuffer (o : ObjectId) (index : Nat) (t : Element) (value : Numeric)
    (isTyped : Bool) (order : Order) (little : Option Bool := none) : Program Unit := do
  let s ← bufferSlots o
  let b ← required s.data
  assertRange b index t.size
  let agent ← agentSettings
  let bytes ← encodeElement agent t value (little.getD agent.littleEndian)
  match b with
  | .shared block _ =>
    let nt := isTyped && t.noTear (isSeqCst order)
    Program.issue (.recordWrite ⟨block,index,t.size⟩ order nt bytes)
  | .packed xs => storeLocal o s xs index bytes

abbrev ModifyBytes := Bytes → Bytes → Bytes

def getModifySetValueInBuffer (o : ObjectId) (index : Nat) (t : Element)
    (value : Numeric) (op : ModifyBytes) : Program Numeric := do
  let s ← bufferSlots o
  let b ← required s.data
  assertRange b index t.size
  let agent ← agentSettings
  let bytes ← encodeElement agent t value agent.littleEndian
  let raw ← match b with
    | .shared block _ => Program.issue (.recordRMW ⟨block,index,t.size⟩ bytes op)
    | .packed xs => do
      let raw := xs.slice index t.size
      let modified := op raw bytes
      if modified.length ≠ t.size then return ← required none
      storeLocal o s xs index modified
      pure raw
  decodeElement t raw agent.littleEndian

end Ecma262.Runtime
