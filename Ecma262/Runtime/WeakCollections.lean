module

public import Ecma262.Runtime.Primitives

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime
open Collections
open CollectionCost (Storage)

def WeakKind.name : WeakKind → JSString
  | .map => lit "WeakMap"
  | .set => lit "WeakSet"
  | .ref => lit "WeakRef"
  | .registry => lit "FinalizationRegistry"

def weakMethods : WeakKind → List (JSString × Nat × WeakMethod)
  | .map =>
    [(lit "delete", 1, .map .delete), (lit "get", 1, .map .get),
     (lit "getOrInsert", 2, .map .getOrInsert),
     (lit "getOrInsertComputed", 2, .map .getOrInsertComputed),
     (lit "has", 1, .map .has), (lit "set", 2, .map .set)]
  | .set =>
    [(lit "add", 1, .set .add), (lit "delete", 1, .set .delete), (lit "has", 1, .set .has)]
  | .ref => [(lit "deref", 0, .deref)]
  | .registry => [(lit "register", 2, .register), (lit "unregister", 1, .unregister)]

def weakMapConstructor (r : Realm) (nt : Option ObjectId) (iterable : Value) :
    Program ObjectId := do
  let some ctor := nt | .raise .typeError
  let proto ← getPrototypeFromConstructor r ctor (fun realm => realm.weakProto .map)
  let obj ← alloc {base := Ordinary.create (some proto), weakMapStorage := some (.load [])}
  if iterable = .undefined ∨ iterable = .null then return obj
  let adder ← get obj (key "set")
  unless ← isCallable adder do return ← .raise .typeError
  let _ ← addEntriesFromIterable r obj iterable adder
  return obj

def weakSetConstructor (r : Realm) (nt : Option ObjectId) (iterable : Value) :
    Program ObjectId := do
  let some ctor := nt | .raise .typeError
  let proto ← getPrototypeFromConstructor r ctor (fun realm => realm.weakProto .set)
  let obj ← alloc {base := Ordinary.create (some proto), weakSetStorage := some (.load [])}
  if iterable = .undefined ∨ iterable = .null then return obj
  let adder ← get obj (key "add")
  unless ← isCallable adder do return ← .raise .typeError
  let it ← getSyncIterator r iterable
  Program.repeatFrom () fun _ => do
    let some v ← it.takeValue r | return .inr obj
    let _ ← it.onAbrupt r (call adder (.object obj) [v])
    return .inl ()

/-- On a miss, the callback can insert the key, delete other keys or change
ordinary properties. Reread the whole cell before the second search. -/
def weakMapCompute (obj : ObjectId) (k callback : Value) : Program Value := do
  let v ← call callback .undefined [k]
  let c ← read obj
  let slot ← required c.weakMapStorage
  let xs := slot.view
  write obj {c with weakMapStorage := some (.load (put k v xs))}
  return v

/-- The shared entry operations compare with the canonical key. On objects
and symbols canonicalization is the identity, so this is SameValue. -/
def weakMapMethod (op : WeakMapMethod) (recv : Value) (args : List Value) :
    Program Value := do
  let obj ← requireObject recv
  let c ← read obj
  let some xs := c.weakMapData | .raise .typeError
  let k := argument args 0
  let v := argument args 1
  unless ← canBeHeldWeakly k do
    match op with
    | .delete | .has => return .boolean false
    | .get => return .undefined
    | _ => return ← .raise .typeError
  match op with
  | .delete =>
    let (ok,ys) := Collections.delete k xs
    if ok then write obj {c with weakMapStorage := some (.load ys)}
    return .boolean ok
  | .get => return mapGet xs k
  | .getOrInsert =>
    if let some w := lookup k xs then return w
    write obj {c with weakMapStorage := some (.load (xs ++ [some (k,v)]))}
    return v
  | .getOrInsertComputed =>
    unless ← isCallable v do return ← .raise .typeError
    if let some w := lookup k xs then return w
    weakMapCompute obj k v
  | .has => return .boolean (has xs k)
  | .set =>
    write obj {c with weakMapStorage := some (.load (put k v xs))}
    return recv

def weakSetMethod (op : WeakSetMethod) (recv : Value) (args : List Value) :
    Program Value := do
  let obj ← requireObject recv
  let c ← read obj
  let some xs := c.weakSetData | .raise .typeError
  let v := argument args 0
  unless ← canBeHeldWeakly v do
    match op with
    | .add => return ← .raise .typeError
    | .delete | .has => return .boolean false
  match op with
  | .add =>
    if has xs v then return recv
    write obj {c with weakSetStorage := some (.load (xs ++ [some (v,())]))}
    return recv
  | .delete =>
    let (ok,ys) := Collections.delete v xs
    if ok then write obj {c with weakSetStorage := some (.load ys)}
    return .boolean ok
  | .has => return .boolean (has xs v)

/- The compiler rewrites point methods to these programs. The rescan
uses the slot returned by the second read, never the pre-call tree. -/
def weakMapComputeIndexed (obj : ObjectId) (k callback : Value) : Program Value := do
  let v ← call callback .undefined [k]
  let c ← read obj
  let slot ← required c.weakMapStorage
  write obj {c with weakMapStorage := some (slot.put k v)}
  return v

/-- The shared entry operations compare with the canonical key. On objects
and symbols canonicalization is the identity, so this is SameValue. -/
def weakMapMethodIndexed (op : WeakMapMethod) (recv : Value) (args : List Value) :
    Program Value := do
  let obj ← requireObject recv
  let c ← read obj
  let some xs := c.weakMapStorage | .raise .typeError
  let k := argument args 0
  let v := argument args 1
  unless ← canBeHeldWeakly k do
    match op with
    | .delete | .has => return .boolean false
    | .get => return .undefined
    | _ => return ← .raise .typeError
  match op with
  | .delete =>
    let (ok,ys) := xs.remove k
    if ok then write obj {c with weakMapStorage := some ys}
    return .boolean ok
  | .get => return (xs.read k).getD .undefined
  | .getOrInsert =>
    if let some w := xs.read k then return w
    write obj {c with weakMapStorage := some (xs.put k v)}
    return v
  | .getOrInsertComputed =>
    unless ← isCallable v do return ← .raise .typeError
    if let some w := xs.read k then return w
    weakMapComputeIndexed obj k v
  | .has => return .boolean (xs.has k)
  | .set =>
    write obj {c with weakMapStorage := some (xs.put k v)}
    return recv

def weakSetMethodIndexed (op : WeakSetMethod) (recv : Value) (args : List Value) :
    Program Value := do
  let obj ← requireObject recv
  let c ← read obj
  let some xs := c.weakSetStorage | .raise .typeError
  let v := argument args 0
  unless ← canBeHeldWeakly v do
    match op with
    | .add => return ← .raise .typeError
    | .delete | .has => return .boolean false
  match op with
  | .add =>
    if xs.has v then return recv
    write obj {c with weakSetStorage := some (xs.put v ())}
    return recv
  | .delete =>
    let (ok,ys) := xs.remove v
    if ok then write obj {c with weakSetStorage := some ys}
    return .boolean ok
  | .has => return .boolean (xs.has v)


@[csimp] theorem weakMapCompute_eq : weakMapCompute = weakMapComputeIndexed := by
  funext obj k callback
  unfold weakMapCompute weakMapComputeIndexed
  apply Ecma262.Runtime.underBind; intro v
  apply Ecma262.Runtime.underBind; intro c
  apply Ecma262.Runtime.underBind; intro slot
  rw [Storage.put_eq]

@[csimp] theorem weakMapMethod_eq : weakMapMethod = weakMapMethodIndexed := by
  funext op recv args
  unfold weakMapMethod weakMapMethodIndexed
  apply Ecma262.Runtime.underBind; intro obj
  apply Ecma262.Runtime.underBind; intro c
  unfold Cell.weakMapData
  cases slot : c.weakMapStorage with
  | none => rfl
  | some t =>
    simp only [Option.map_some,Storage.read_eq,Storage.put_eq,Storage.has_eq,Storage.remove_eq,
      Collections.mapGet,weakMapCompute_eq]
    cases op <;> try rfl
    generalize argument args 0 = k
    cases hit : lookup k t.view with
    | some => rfl
    | none =>
      rw [CollectionKeys.put_miss hit]
      cases k <;> rfl

@[csimp] theorem weakSetMethod_eq : weakSetMethod = weakSetMethodIndexed := by
  funext op recv args
  unfold weakSetMethod weakSetMethodIndexed
  apply Ecma262.Runtime.underBind; intro obj
  apply Ecma262.Runtime.underBind; intro c
  unfold Cell.weakSetData
  cases slot : c.weakSetStorage with
  | none => rfl
  | some t =>
    simp only [Option.map_some,Storage.put_eq,Storage.has_eq,Storage.remove_eq]
    cases op <;> try rfl
    generalize argument args 0 = k
    unfold Collections.has
    cases hit : lookup k t.view with
    | some => rfl
    | none =>
      rw [CollectionKeys.put_miss hit]
      cases k <;> rfl

end Ecma262.Runtime
