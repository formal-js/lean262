module

public import Ecma262.Runtime.HelperBase
public import Ecma262.Runtime.Uint8

@[expose] public section

namespace Ecma262.Runtime
namespace Zip

def options (r : Realm) (raw : Value) : Program (ZipMode × Option ObjectId) := do
  let obj ← getOptionsObject raw
  let some name ← getStringOption r obj (key "mode") .reject
    (some [lit "shortest",lit "longest",lit "strict"]) (.string (lit "shortest")) | required none
  if name = lit "shortest" then return (.shortest,none)
  if name = lit "strict" then return (.strict,none)
  let pad ← get obj (key "padding")
  if pad = .undefined then return (.longest,none)
  return (.longest,some (← requireObject pad))

def inputs (r : Realm) (iterables : Value) : Program (List IteratorRecord) := do
  let input ← getSyncIterator r iterables
  Program.repeatFrom ([] : List IteratorRecord) fun its => do
    let some item ← ifAbruptCloseIterators r its (input.takeValue r) | return .inr its
    let it ← ifAbruptCloseIterators r (input :: its) (getIteratorFlattenable r item false)
    return .inl (its ++ [it])

def padding (r : Realm) (its : List IteratorRecord) (obj : ObjectId) : Program (List Value) := do
  let it ← ifAbruptCloseIterators r its (getSyncIterator r (.object obj))
  let mut out := []
  for _ in its do
    let some v ← ifAbruptCloseIterators r its (it.takeValue r) |
      return out ++ List.replicate (its.length - out.length) .undefined
    out := out ++ [v]
  ifAbruptCloseIterators r its (it.close r (.ok ()))
  return out

def keyedInputs (r : Realm) (obj : ObjectId) : Program (List Key × List IteratorRecord) := do
  let all ← invoke obj .ownKeys
  let mut keys := []
  let mut its := []
  for k in all do
    let prop ← ifAbruptCloseIterators r its (invoke obj (.own k))
    if prop.any Property.enumerable then
      let value ← ifAbruptCloseIterators r its (get obj k)
      unless value = .undefined do
        let it ← ifAbruptCloseIterators r its (getIteratorFlattenable r value false)
        keys := keys ++ [k]
        its := its ++ [it]
  return (keys,its)

def start (r : Realm) (keyed : Bool) (iterables opts : Value) : Program Value := do
  let obj ← requireObject iterables
  let (mode,pad) ← options r opts
  let (keys,its) ← if keyed then do
      let (ks,its) ← keyedInputs r obj
      pure (some ks,its)
    else do pure (none,← inputs r iterables)
  let pads ← match mode,pad,keys with
    | .longest,none,_ => pure (List.replicate its.length Value.undefined)
    | .longest,some p,none => padding r its p
    | .longest,some p,some ks => ks.mapM fun k => ifAbruptCloseIterators r its (get p k)
    | _,_,_ => pure []
  createIteratorHelper r (.zip ⟨its.map some,mode,pads,keys⟩)

def finishResults (r : Realm) (keys : Option (List Key)) (results : List Value) : Program Value := do
  let some keys := keys | return .object (← createArrayFromList r results)
  let obj ← ordinaryObjectCreate none
  for (k,v) in keys.zip results do createDataPropertyOrThrow obj k v
  return .object obj

abbrev Row := Option (Value × ZipState)

def mismatch (r : Realm) (openIters : List IteratorRecord) : Program Row := do
  let error ← thrownValue r (.fault .typeError)
  iteratorCloseAll r openIters (.error (.thrown error))

/-- When the first iterator ends under strict mode, probe the remaining
iterators with IteratorStep. Reading their value getters would be observable. -/
def strictTail (r : Realm) : List IteratorRecord → Program Row
  | [] => return none
  | it :: tail => do
    let (_,reply) ← it.step r
    match reply with
    | .error e => iteratorCloseAll r tail (.error e)
    | .ok (some _) => mismatch r (it :: tail)
    | .ok none => strictTail r tail

/-- Slots are indexed by occurrence. Identical input objects can have
multiple Iterator Records, and ending one removes just that occurrence. -/
def step (r : Realm) (z : ZipState) : Program Row := do
  if z.slots.isEmpty then return none
  let mut live := z.slots
  let mut results := []
  for (slot,i) in z.slots.zipIdx do
    let some it := slot | do
      results := (← required z.padding[i]?) :: results
      continue
    let (_,reply) ← it.stepValue r
    match reply with
    | .ok (some v) => results := v :: results
    | .error e =>
      return ← iteratorCloseAll r ((live.set i none).filterMap id) (.error e)
    | .ok none =>
      live := live.set i none
      let remaining := live.filterMap id
      match z.mode with
      | .shortest => return ← iteratorCloseAll r remaining (.ok none)
      | .strict =>
        if i ≠ 0 then return ← mismatch r remaining
        return ← strictTail r remaining
      | .longest =>
        if remaining.isEmpty then return none
        results := (← required z.padding[i]?) :: results
  let out ← finishResults r z.keys results.reverse
  return some (out,{z with slots := live})

end Zip
end Ecma262.Runtime
