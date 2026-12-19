module

public import Ecma262.Runtime.IteratorLazyIds
public import Ecma262.Runtime.Keyed
public import Ecma262.Runtime.HelperBase

@[expose] public section

namespace Ecma262.Runtime
namespace LazyFn

abbrev Yield := Option (Value × LazyState)

/-- No ToNumber coercion is performed for chunks or windows. -/
def size (value : Value) : Program Nat := do
  let .number n := value | .raise .typeError
  unless n.isIntegral do return ← .raise .typeError
  let k := n.intForBits
  if k < 1 ∨ k > 2^32 - 1 then return ← .raise .rangeError
  return k.toNat

def allowPartial (undersized : Value) : Program Bool := do
  if undersized = .undefined ∨ undersized = .string (lit "only-full") then return false
  if undersized = .string (lit "allow-partial") then return true
  .raise .typeError

/-- The finite upper bound is checked before truncation. The lower
bound is checked afterwards, so negative fractions above -1 work. -/
def limit (r : Realm) (value : Value) : Program Number := do
  let n ← interpret (toNumber r.options value)
  if n.isNaN then return ← .raise .rangeError
  if n.isFinite && (Number.ofInt (2^53 - 1)).lessThan n == some true then
    return ← .raise .rangeError
  match ← interpret (toIntegerOrInfinity r.options (.number n)) with
  | .inf true => .raise .rangeError
  | .inf false => return .inf false
  | .finite z =>
    if z < 0 then return ← .raise .rangeError
    return Number.ofInt z

def captureIterable (r : Realm) (item : Value) : Program LazyIterable := do
  let obj ← requireObject item
  let some method ← getMethod r item (.sym r.iteratorSymbol) | .raise .typeError
  return ⟨method,obj⟩

def checkedCallback (fn : Value) : Program Unit := do
  unless ← isCallable fn do .raise .typeError

/-- Validation uses a temporary record, so invalid arguments initiate
IteratorClose before even looking up "next". Getting "next" itself is
outside the part protected by IfAbruptCloseIterator. -/
def prepare (r : Realm) (op : IteratorLazyMethod) (recv : Value) (args : List Value) :
    Program LazyState := do
  let record : Program IteratorRecord := do return ⟨← requireObject recv,.undefined,false⟩
  let a := argument args 0
  match op with
  | .chunks | .windows =>
    let tmp ← record
    let obj := tmp.iterator
    let n ← tmp.onAbrupt r (size a)
    if op = .chunks then return .chunks (← getIteratorDirect obj) n
    let partialOk ← tmp.onAbrupt r (allowPartial (argument args 1))
    return .windows (← getIteratorDirect obj) n partialOk []
  | .drop | .take =>
    let tmp ← record
    let obj := tmp.iterator
    let remaining ← tmp.onAbrupt r (limit r a)
    let it ← getIteratorDirect obj
    return if op = .drop then .drop it remaining else .take it remaining
  | .filter | .flatMap | .map =>
    let tmp ← record
    let obj := tmp.iterator
    tmp.onAbrupt r (checkedCallback a)
    let it ← getIteratorDirect obj
    if op = .filter then return .filter it a none
    if op = .flatMap then return .flatMap it a .zero none
    return .map it a none
  | .concat => return .concat (← args.mapM (captureIterable r)) none

def concat (r : Realm) (unopened : List LazyIterable) (active : Option IteratorRecord) :
    Program Yield :=
  Program.repeatFrom (unopened,active) fun (pending,current) => do
    match current with
    | none =>
      let next :: rest := pending | return .inr none
      let it ← getIteratorFromMethod (.object next.iterable) next.openMethod
      return .inl (rest,some it)
    | some it =>
      let some v ← it.takeValue r | return .inl (pending,none)
      return .inr (some (v,.concat pending (some it)))

def yieldList (r : Realm) (buffer : List Value) (next : LazyState) : Program Yield := do
  return some (.object (← createArrayFromList r buffer),next)

/-- A full chunk has not consumed a terminal step. Only the short final
yield needs the continuation that returns without closing anything. -/
def chunks (r : Realm) (it : IteratorRecord) (n : Nat) : Program Yield :=
  Program.repeatFrom ([] : List Value) fun rev => do
    let some v ← it.takeValue r | do
      if rev.isEmpty then return .inr none
      return .inr (← yieldList r rev.reverse .lastPartial)
    let rev := v :: rev
    if rev.length = n then return .inr (← yieldList r rev.reverse (.chunks it n))
    return .inl rev

def slide (n : Nat) (buffer : List Value) (v : Value) : List Value :=
  (if buffer.length = n then buffer.tail else buffer) ++ [v]

def windows (r : Realm) (it : IteratorRecord) (n : Nat) (partialOk : Bool)
    (buffer : List Value) : Program Yield :=
  Program.repeatFrom buffer fun buf => do
    let some v ← it.takeValue r | do
      if partialOk && !buf.isEmpty && buf.length < n then
        return .inr (← yieldList r buf .lastPartial)
      return .inr none
    let next := slide n buf v
    if next.length = n then
      return .inr (← yieldList r next (.windows it n partialOk next))
    return .inl next

/-- During the skip phase IteratorStep does not read the result's value.
For +∞ this loop can consume an unbounded source without yielding. -/
def drop (r : Realm) (it : IteratorRecord) (remaining : Number) : Program Yield :=
  Program.repeatFrom remaining fun k => do
    if Number.zero.lessThan k == some true then
      let rest := k.subtract .one
      let some _ ← Program.endWith (← it.step r).2 | return .inr none
      return .inl rest
    let some v ← it.takeValue r | return .inr none
    return .inr (some (v,.drop it k))

def take (r : Realm) (it : IteratorRecord) (remaining : Number) : Program Yield := do
  if remaining = Number.zero then return ← it.close r (.ok none)
  let rest := remaining.subtract .one
  let some v ← it.takeValue r | return none
  return some (v,.take it rest)

def resumeCounter : Option Number → Number
  | none => .zero
  | some n => n.add .one

def callback (r : Realm) (it : IteratorRecord) (fn value : Value) (counter : Number) :
    Program Value :=
  it.onAbrupt r (call fn .undefined [value,.number counter])

def map (r : Realm) (it : IteratorRecord) (mapper : Value) (previous : Option Number) :
    Program Yield := do
  let counter := resumeCounter previous
  let some v ← it.takeValue r | return none
  let mapped ← callback r it mapper v counter
  return some (mapped,.map it mapper (some counter))

def filter (r : Realm) (it : IteratorRecord) (predicate : Value) (previous : Option Number) :
    Program Yield :=
  Program.repeatFrom (resumeCounter previous) fun counter => do
    let some v ← it.takeValue r | return .inr none
    let selected ← callback r it predicate v counter
    if selected.toBoolean r.options.web then
      return .inr (some (v,.filter it predicate (some counter)))
    return .inl (counter.add .one)

/-- Failure stepping an inner iterator closes only the outer iterator.
An abrupt resumption at Yield instead closes both, inner first, via
LazyState.openIterators. Advance the counter only once the inner is done. -/
def flatMap (r : Realm) (it : IteratorRecord) (mapper : Value) (counter : Number)
    (inner : Option IteratorRecord) : Program Yield :=
  Program.repeatFrom (counter,inner) fun (k,active) => do
    match active with
    | none =>
      let some v ← it.takeValue r | return .inr none
      let mapped ← callback r it mapper v k
      let next ← it.onAbrupt r (getIteratorFlattenable r mapped false)
      return .inl (k,some next)
    | some current =>
      let some v ← it.onAbrupt r (current.takeValue r) | return .inl (k.add .one,none)
      return .inr (some (v,.flatMap it mapper k (some current)))

end LazyFn

def iteratorLazy (r : Realm) (op : IteratorLazyMethod) (recv : Value) (args : List Value) :
    Program Value := do
  createIteratorHelper r (.lazy (← LazyFn.prepare r op recv args))

def lazyStep (r : Realm) (s : LazyState) : Program (Option (Value × LazyState)) :=
  match s with
  | .concat pending active => LazyFn.concat r pending active
  | .chunks it n => LazyFn.chunks r it n
  | .drop it left => LazyFn.drop r it left
  | .filter it fn prev => LazyFn.filter r it fn prev
  | .flatMap it fn k active => LazyFn.flatMap r it fn k active
  | .map it fn prev => LazyFn.map r it fn prev
  | .take it left => LazyFn.take r it left
  | .windows it n allow buf => LazyFn.windows r it n allow buf
  | .lastPartial => .done none

def iteratorLazyMethods : List (JSString × Nat × IteratorLazyMethod) := [
  (lit "chunks",1,.chunks), (lit "drop",1,.drop), (lit "filter",1,.filter),
  (lit "flatMap",1,.flatMap), (lit "map",1,.map), (lit "take",1,.take),
  (lit "windows",1,.windows)]

end Ecma262.Runtime
