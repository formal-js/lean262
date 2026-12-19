module

public import Ecma262.Runtime.Object

@[expose] public section

namespace Ecma262.Runtime

def boundFunctionCreate (target : ObjectId) (thisValue : Value) (boundArgs : List Value) :
    Program ObjectId := do
  let p ← invoke target .getProto
  let ctor := (← read target).constructor
  alloc { base := Ordinary.create p, flavor := .bound target thisValue boundArgs,
          callable := true, constructor := ctor }

def arrayBase (proto : Option ObjectId) (length : Nat) :=
  (Ordinary.create proto).put lengthKey
    ⟨.data (.number (Number.ofInt length)) true,false,false⟩

def arrayCreate (r : Realm) (n : Nat) (proto : Option ObjectId := none) : Program ObjectId := do
  if n > 4294967295 then return ← .raise .rangeError
  alloc { base := arrayBase (some (proto.getD r.arrayProto)) n, flavor := .array }

def lengthChange (d : Descriptor) (n : Nat) (w : Option Bool) : Descriptor :=
  { d with fields := .data (some (.number (Number.ofInt n))) w }

/-- Descending deletion. On failure, larger keys already deleted stay
deleted and the length is restored to one past the non-configurable key. -/
def shrink (d : Descriptor) (writable : Bool) (a : Ordinary) :
    List (Nat × Key) → Bool × Ordinary
  | [] =>
    if writable then (true,a)
    else a.defineOwnProperty lengthKey { fields := .data none (some false) }
  | (idx,key) :: keys =>
    let (ok,b) := a.delete key
    if ok then shrink d writable b keys
    else (false,(b.defineOwnProperty lengthKey (lengthChange d (idx+1) (some writable))).2)

def resize (a : Ordinary) (old : Nat) (oldWritable : Bool) (d : Descriptor) (n : Nat)
    (w : Option Bool) : Bool × Ordinary := Id.run do
  if n ≥ old then return a.defineOwnProperty lengthKey (lengthChange d n w)
  if !oldWritable then return (false,a)
  let newWritable := w.getD true
  let temporary := lengthChange d n (if newWritable then w else some true)
  let (ok,b) := a.defineOwnProperty lengthKey temporary
  if !ok then return (false,a)
  let high := b.ownPropertyKeys.reverse.filterMap fun k => do
    let i ← Ordinary.arrayIndex k
    guard (i ≥ n)
    return (i,k)
  return shrink d newWritable b high

def arraySetLength (r : Realm) (o : ObjectId) (c : Cell) (d : Descriptor) : Program Bool := do
  let .data (some v) w := d.fields | saveChange o c (c.base.defineOwnProperty lengthKey d)
  -- Both calls can execute user code. Only inspect the old length afterwards.
  let newLength ← interpret (toUint32 r.options v)
  let numberLength ← interpret (toNumber r.options v)
  unless newLength.sameValueZero numberLength do return ← .raise .rangeError
  let (current,old,oldWritable) ← Program.issue (.readArray o)
  let (ok,b) := resize current.base old oldWritable d newLength.toUint32 w
  write o { current with base := b }
  return ok

def arrayDefine (r : Realm) (o : ObjectId) (c : Cell) (k : Key) (d : Descriptor) :
    Program Bool := do
  if k = lengthKey then return ← arraySetLength r o c d
  let some i := Ordinary.arrayIndex k | saveChange o c (c.base.defineOwnProperty k d)
  let (a,n,w) ← Program.issue (.readArray o)
  if i ≥ n ∧ w = false then return false
  let (ok,b) := a.base.defineOwnProperty k d
  if !ok then return false
  let updated := if i < n then b else
    (b.defineOwnProperty lengthKey (lengthChange {} (i+1) none)).2
  write o { a with base := updated }
  return true

def arrayBody (r : Realm) (o : ObjectId) (c : Cell) : Method α → Option (Program α)
  | .defineOwn k d => some (arrayDefine r o c k d)
  | .isArray => some (.done true)
  | m => ordinaryBody o c m

def indexKey (i : Nat) : Program Key := do
  return .str (← Program.issue (.format (Number.ofInt i) decimal)).val

def createArrayFromList (r : Realm) (items : List Value) : Program ObjectId := do
  let a ← arrayCreate r 0
  for (item,i) in items.zipIdx do
    createDataPropertyOrThrow a (← indexKey i) item
  return a

def stringGetOwnProperty (r : Realm) (s : JSString) (k : Key) : Program (Option Property) := do
  let .str text := k | return none
  let some n ← interpret (canonicalNumericIndexString r.options text) | return none
  if !n.isIntegral || n == .negZero || n.intForBits < 0 then return none
  let i := n.intForBits.toNat
  if h : i < s.val.length then
    let scalar : JSString := ⟨[s.val[i]], by simp⟩
    return some ⟨.data (.string scalar) false,true,false⟩
  return none

def stringOwn (r : Realm) (c : Cell) (s : JSString) (k : Key) : Program (Option Property) := do
  if let some prop := c.base.own k then return some prop
  stringGetOwnProperty r s k

def stringDefine (r : Realm) (o : ObjectId) (c : Cell) (s : JSString) (k : Key) (d : Descriptor) :
    Program Bool := do
  let current ← stringGetOwnProperty r s k
  if current.isSome then return d.compatible c.base.extensible current
  saveChange o c (c.base.defineOwnProperty k d)

def stringKeys (c : Cell) (s : JSString) : Program (List Key) := do
  let virtual ← (List.range s.val.length).mapM indexKey
  return virtual ++ c.base.ownPropertyKeys.filter fun k =>
    match Ordinary.arrayIndex k with | none => true | some i => decide (i ≥ s.val.length)

def stringDelete (r : Realm) (o : ObjectId) (c : Cell) (s : JSString) (k : Key) :
    Program Bool := do
  let some prop ← stringOwn r c s k | return true
  if !prop.configurable then return false
  write o { c with base := c.base.remove k }
  return true

def stringBody (r : Realm) (o : ObjectId) (c : Cell) (s : JSString) :
    Method α → Option (Program α)
  | .own k => some (stringOwn r c s k)
  | .defineOwn k d => some (stringDefine r o c s k d)
  | .ownKeys => some (stringKeys c s)
  | .delete k => some (stringDelete r o c s k)
  | m => ordinaryBody o c m

def immutableBody (o : ObjectId) (c : Cell) : Method α → Option (Program α)
  | .setProto p => some (.done (decide (p = c.base.prototype)))
  | m => ordinaryBody o c m

theorem shrink_locked (a : Ordinary) (old n : Nat) (d : Descriptor) (w : Option Bool)
    (lt : n < old) : resize a old false d n w = (false,a) := by
  simp [resize, Nat.not_le.mpr lt]

theorem array_new_length (p : Option ObjectId) (n : Nat) :
    (arrayBase p n).own lengthKey = some ⟨.data (.number (Number.ofInt n)) true,false,false⟩ := by
  simp [arrayBase, Ordinary.put]

end Ecma262.Runtime
