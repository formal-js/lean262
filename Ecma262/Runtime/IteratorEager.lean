module

public import Ecma262.Runtime.IteratorEagerIds
public import Ecma262.Runtime.Iterator

@[expose] public section

namespace Ecma262.Runtime

def iteratorConstructor (r : Realm) (nt : Option ObjectId) : Program ObjectId := do
  let some target := nt | .raise .typeError
  if target = r.iteratorConstructor then return ← .raise .typeError
  ordinaryCreateFromConstructor r target Realm.iteratorProto

def setterThatIgnoresPrototypeProperties (recv : Value) (home : ObjectId) (k : Key)
    (value : Value) : Program Unit := do
  let obj ← requireObject recv
  if obj = home then return ← .raise .typeError
  if ← hasOwnProperty obj k then set obj k value true
  else createDataPropertyOrThrow obj k value

namespace IteratorFn

def fromSource (r : Realm) (src : Value) : Program Value := do
  let it ← getIteratorFlattenable r src true
  let obj := Value.object it.iterator
  if ← ordinaryHasInstance r (.object r.iteratorConstructor) obj then return obj
  let wrapper ← alloc {
    base := Ordinary.create (some r.wrapForValidIteratorProto)
    wrappedIterator := some it }
  return .object wrapper

def wrapped (recv : Value) : Program IteratorRecord := do
  let obj ← requireObject recv
  let some it := (← read obj).wrappedIterator | .raise .typeError
  return it

/-- The wrapper forwards the cached method's result without applying
IteratorNext's object check. -/
def wrapNext (recv : Value) : Program Value := do
  let it ← wrapped recv
  call it.nextMethod (.object it.iterator)

def wrapReturn (r : Realm) (recv : Value) : Program Value := do
  let obj := Value.object (← wrapped recv).iterator
  let some f ← getMethod r obj (key "return") |
    return .object (← createIterResultObject r .undefined true)
  call (.object f) obj

def dispose (r : Realm) (recv : Value) : Program Value := do
  if let some f ← getMethod r recv (key "return") then
    let _ ← call (.object f) recv
  return .undefined

/-- Early argument checks can close the iterator before reading "next". -/
def initial (obj : ObjectId) : IteratorRecord := ⟨obj,.undefined,false⟩

def withCallback (r : Realm) (recv callback : Value) : Program IteratorRecord := do
  let obj ← requireObject recv
  unless ← isCallable callback do return ← closeWithError r (initial obj) .typeError
  getIteratorDirect obj

inductive Visit where
  | every | some | find | forEach

def Visit.exhausted : Visit → Value
  | .every => .boolean true
  | .some => .boolean false
  | .find | .forEach => .undefined

def Visit.stop : Visit → Value → Bool → Option Value
  | .every,_,false => .some (.boolean false)
  | .some,_,true => .some (.boolean true)
  | .find,value,true => .some value
  | _,_,_ => none

/-- The callback receives a Number counter. Binary64 addition leaves
2^53 unchanged even when the iterator continues indefinitely. -/
def visit (r : Realm) (mode : Visit) (recv callback : Value) : Program Value := do
  let it ← withCallback r recv callback
  Program.repeatFrom Number.zero fun counter => do
    let some v ← it.takeValue r | return .inr mode.exhausted
    let answer ← it.onAbrupt r (call callback .undefined [v,.number counter])
    if let some result := mode.stop v (answer.toBoolean r.options.web) then
      return .inr (← it.close r (.ok result))
    return .inl (counter.add .one)

def reduce (r : Realm) (recv reducer : Value) (start : Option Value) : Program Value := do
  let it ← withCallback r recv reducer
  let state ← match start with
    | some x => pure (x,Number.zero)
    | none => do
      let some v ← it.takeValue r | .raise .typeError
      pure (v,Number.one)
  Program.repeatFrom state fun (acc,counter) => do
    let some v ← it.takeValue r | return .inr acc
    let result ← it.onAbrupt r (call reducer .undefined [acc,v,.number counter])
    return .inl (result,counter.add .one)

/-- No coercion is performed. Positive infinity skips every yielded
value while continuing to step the iterator. -/
def skipCount : Value → Result Number
  | .undefined => .ok .zero
  | .number (.inf true) => .error .rangeError
  | .number (.inf false) => .ok (.inf false)
  | .number n =>
    if !n.isIntegral then .error .typeError
    else if n.intForBits < 0 ∨ n.intForBits ≥ 2^53 then .error .rangeError
    else .ok n
  | _ => .error .typeError

def includes (r : Realm) (recv search skipped : Value) : Program Value := do
  let obj ← requireObject recv
  let limit ← (initial obj).onAbrupt r (.fromResult (skipCount skipped))
  let it ← getIteratorDirect obj
  Program.repeatFrom Number.zero fun count => do
    let some v ← it.takeValue r | return .inr (.boolean false)
    if count.lessThan limit == some true then return .inl (count.add .one)
    if v.sameValueZero search then return .inr (← it.close r (.ok (.boolean true)))
    return .inl count

def join (r : Realm) (recv separator : Value) : Program Value := do
  let obj ← requireObject recv
  let sep ← if separator = .undefined then pure (lit ",")
    else (initial obj).onAbrupt r (interpret (toJSString r.options separator))
  let it ← getIteratorDirect obj
  Program.repeatFrom (JSString.empty,true) fun (result,first) => do
    let some v ← it.takeValue r | return .inr (.string result)
    let part ← if first then pure result else buildString (result.val ++ sep.val)
    if v = .undefined ∨ v = .null then return .inl (part,false)
    let s ← it.onAbrupt r (interpret (toJSString r.options v))
    return .inl (← buildString (part.val ++ s.val),false)

def toArray (r : Realm) (recv : Value) : Program Value := do
  let it ← getIteratorDirect (← requireObject recv)
  return .object (← createArrayFromList r (← it.toList r))

end IteratorFn

def iteratorEagerMethods : List (JSString × Nat × IteratorEagerMethod) := [
  (lit "every",1,.every), (lit "find",1,.find), (lit "forEach",1,.forEach),
  (lit "includes",1,.includes), (lit "join",1,.join), (lit "reduce",1,.reduce),
  (lit "some",1,.some), (lit "toArray",0,.toArray)]

def iteratorEager (r : Realm) (op : IteratorEagerMethod) (recv : Value) (args : List Value) :
    Program Value := do
  let first := args[0]?.getD Value.undefined
  match op with
  | .fromSource => IteratorFn.fromSource r first
  | .wrapNext => IteratorFn.wrapNext recv
  | .wrapReturn => IteratorFn.wrapReturn r recv
  | .getConstructor => return .object r.iteratorConstructor
  | .setConstructor =>
    setterThatIgnoresPrototypeProperties recv r.iteratorProto (key "constructor") first
    return .undefined
  | .getTag => return .string (lit "Iterator")
  | .setTag =>
    setterThatIgnoresPrototypeProperties recv r.iteratorProto (.sym r.tagSymbol) first
    return .undefined
  | .dispose => IteratorFn.dispose r recv
  | .every => IteratorFn.visit r .every recv first
  | .find => IteratorFn.visit r .find recv first
  | .forEach => IteratorFn.visit r .forEach recv first
  | .some => IteratorFn.visit r .some recv first
  | .includes => IteratorFn.includes r recv first (args[1]?.getD .undefined)
  | .join => IteratorFn.join r recv first
  | .reduce => IteratorFn.reduce r recv first args[1]?
  | .toArray => IteratorFn.toArray r recv

end Ecma262.Runtime
