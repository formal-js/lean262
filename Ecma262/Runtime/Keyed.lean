module

public import Ecma262.Runtime.IndexedCombination

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime
open Collections

def argument (args : List Value) (index : Nat) : Value := args[index]?.getD .undefined

def mapEntries (obj : ObjectId) : Program MapData := do
  let some xs := (← read obj).mapData | .raise .typeError
  return xs

def setEntries (obj : ObjectId) : Program SetData := do
  let some xs := (← read obj).setData | .raise .typeError
  return xs

def writeMap (obj : ObjectId) (xs : MapData) : Program Unit := do
  write obj { ← read obj with mapStorage := some (.load xs) }

def writeSet (obj : ObjectId) (xs : SetData) : Program Unit := do
  write obj { ← read obj with setStorage := some (.load xs) }

def mapConstructor (r : Realm) (nt : Option ObjectId) (items : Value) : Program ObjectId := do
  let some ctor := nt | .raise .typeError
  let proto ← getPrototypeFromConstructor r ctor Realm.mapProto
  let obj ← alloc {base := Ordinary.create (some proto), mapStorage := some (.load [])}
  if items = .undefined ∨ items = .null then return obj
  let adder ← get obj (key "set")
  unless ← isCallable adder do return ← .raise .typeError
  let _ ← addEntriesFromIterable r obj items adder
  return obj

def setConstructor (r : Realm) (nt : Option ObjectId) (items : Value) : Program ObjectId := do
  let some ctor := nt | .raise .typeError
  let proto ← getPrototypeFromConstructor r ctor Realm.setProto
  let obj ← alloc {base := Ordinary.create (some proto), setStorage := some (.load [])}
  if items = .undefined ∨ items = .null then return obj
  let adder ← get obj (key "add")
  unless ← isCallable adder do return ← .raise .typeError
  let it ← getSyncIterator r items
  Program.repeatFrom () fun _ => do
    let some v ← it.takeValue r | return .inr obj
    let _ ← it.onAbrupt r (call adder (.object obj) [v])
    return .inl ()

def mapGroupBy (r : Realm) (items callback : Value) : Program Value := do
  let groups ← groupBy r items callback (fun v => return canon v)
  let obj ← construct r.mapConstructor
  for (k,vs) in groups do
    let elements ← createArrayFromList r vs
    writeMap obj ((← mapEntries obj) ++ [some (k,.object elements)])
  return .object obj

def forEachEntry (entries : ObjectId → Program (Entries α)) (project : Value → α → Value)
    (obj : ObjectId) (callback thisArg : Value) : Program Value := do
  unless ← isCallable callback do return ← .raise .typeError
  Program.repeatFrom (Cursor.active 0) fun i => do
    let (entry,j) := Collections.next (← entries obj) i
    let some (k,v) := entry | return .inr .undefined
    let _ ← call callback thisArg [project k v,k,.object obj]
    return .inl j

/-- The iterator implementation lives above the generator layer.
Receiver and [[MapData]] checks precede the iterator allocation. -/
def mapMethodWith (iterator : Realm → ObjectId → IterKind → Program Value)
    (r : Realm) (method : MapMethod) (recv : Value) (args : List Value) :
    Program Value := do
  let obj ← requireObject recv
  let xs ← mapEntries obj
  let k := argument args 0
  let v := argument args 1
  match method with
  | .clear => writeMap obj (clear xs); return .undefined
  | .delete =>
    let (ok,ys) := Collections.delete k xs
    writeMap obj ys
    return .boolean ok
  | .iter kind => iterator r obj kind
  | .forEach => forEachEntry mapEntries (fun _ val => val) obj k v
  | .get => return mapGet xs k
  | .getOrInsert =>
    let (out,ys) := getOrInsert xs k v
    writeMap obj ys
    return out
  | .getOrInsertComputed =>
    match ← Program.fromResult (getOrInsertComputed xs k (← isCallable v)) with
    | .hit out => return out
    | .invoke arg resumeWith =>
      let value ← call v .undefined [arg]
      let (out,ys) := resumeWith (← mapEntries obj) value
      writeMap obj ys
      return out
  | .has => return .boolean (Collections.has xs k)
  | .set => writeMap obj (put k v xs); return recv
  | .size => return .number (sizeValue xs)

/-- Both receiver mutation by the set-like argument and iterator closing
on early exit happen in the same heap as the calling method. -/
def setCombineList (r : Realm) (obj : ObjectId) (op : SetOp) (other : Value) : Program Value := do
  let recd ← interpret (getSetRecord r.options other)
  let initial : Stage IteratorRecord ⊕ Action IteratorRecord :=
    start op (← setEntries obj) recd.size
  Program.repeatFrom initial fun state => do
    let current ← setEntries obj
    let action := match state with
      | .inl stage => advance current stage
      | .inr ready => ready
    match action with
    | .getIterator next =>
      let it ← getIteratorFromMethod other recd.keysMethod
      return .inl (.inl (next it (← setEntries obj)))
    | .has k next =>
      let answer ← call (.object recd.hasMethod) other [k]
      return .inl (.inl (next (answer.toBoolean r.options.web)))
    | .stepIterator it next =>
      let v ← it.takeValue r
      return .inl (.inl (next (← setEntries obj) v))
    | .closeIterator it next =>
      it.close r (.ok ())
      return .inl (.inl next)
    | .returnFlag b => return .inr (.boolean b)
    | .createSet ys =>
      let id ← alloc {base := Ordinary.create (some r.setProto), setStorage := some (.load ys)}
      return .inr (.object id)

def setMethodWith (iterator : Realm → ObjectId → Bool → Program Value)
    (r : Realm) (method : SetMethod) (recv : Value) (args : List Value) :
    Program Value := do
  let obj ← requireObject recv
  let xs ← setEntries obj
  let k := argument args 0
  match method with
  | .add => writeSet obj (setAdd xs k); return recv
  | .clear => writeSet obj (clear xs); return .undefined
  | .delete =>
    let (ok,ys) := Collections.delete k xs
    writeSet obj ys
    return .boolean ok
  | .iter pairs => iterator r obj pairs
  | .forEach => forEachEntry setEntries (fun val _ => val) obj k (argument args 1)
  | .has => return .boolean (setHas xs k)
  | .size => return .number (sizeValue xs)
  | .combine op => setCombine r obj op k

open CollectionCost (Storage)

def mapIndex (o : ObjectId) : Program (Storage Value) := do
  let some s := (← read o).mapStorage | .raise .typeError
  return s

def storeMap (o : ObjectId) (s : Storage Value) : Program Unit := do
  write o {← read o with mapStorage := some s}

def storeSet (o : ObjectId) (s : Storage Unit) : Program Unit := do
  write o {← read o with setStorage := some s}

theorem underBind {p : Program α} {g h : α → Program β}
    (eq : ∀ x, g x = h x) : (p >>= g) = (p >>= h) := by rw [funext eq]

theorem mapIndex_bind (o : ObjectId) (k : MapData → Program α) :
    (mapEntries o >>= k) = (mapIndex o >>= fun s => k s.view) := by
  simp only [mapEntries,mapIndex,Bind.bind,Program.bind_assoc,Cell.mapData]
  apply underBind
  intro c
  cases c.mapStorage <;> rfl

theorem setIndex_bind (o : ObjectId) (k : SetData → Program α) :
    (setEntries o >>= k) = (setIndexData o >>= fun s => k s.view) := by
  simp only [setEntries,setIndexData,Bind.bind,Program.bind_assoc,Cell.setData]
  apply underBind
  intro c
  cases c.setStorage <;> rfl

private def indexedEach (load : ObjectId → Program (Storage α)) (project : Value → α → Value)
    (obj : ObjectId) (callback thisArg : Value) : Program Value := do
  unless ← isCallable callback do return ← .raise .typeError
  Program.repeatFrom (Cursor.active 0) fun i => do
    let (entry,j) := (← load obj).next i
    let some (k,v) := entry | return .inr .undefined
    let _ ← call callback thisArg [project k v,k,.object obj]
    return .inl j

private theorem eachMap (o : ObjectId) (callback thisArg : Value) :
    forEachEntry mapEntries (fun _ v => v) o callback thisArg =
      indexedEach mapIndex (fun _ v => v) o callback thisArg := by
  simp only [forEachEntry,indexedEach,mapIndex_bind,Storage.next_eq]
  rfl

private theorem eachSet (o : ObjectId) (callback thisArg : Value) :
    forEachEntry setEntries (fun v _ => v) o callback thisArg =
      indexedEach setIndexData (fun v _ => v) o callback thisArg := by
  simp only [forEachEntry,indexedEach,setIndex_bind,Storage.next_eq]
  rfl

/-- Callability is checked even on a hit. On a miss the callback runs
before the second slot read. The saved tree is never used for that write. -/
private def indexedCompute (o : ObjectId) (s : Storage Value) (k cb : Value) :
    Program Value := do
  unless ← isCallable cb do return ← .raise .typeError
  if let some v := s.read k then return v
  let v ← call cb .undefined [canon k]
  let current ← mapIndex o
  storeMap o (current.put k v)
  return v

def mapMethodIndexed (iterator : Realm → ObjectId → IterKind → Program Value)
    (r : Realm) (method : MapMethod) (recv : Value) (args : List Value) :
    Program Value := do
  let obj ← requireObject recv
  let s ← mapIndex obj
  let k := argument args 0
  let v := argument args 1
  match method with
  | .clear => storeMap obj s.clear; return .undefined
  | .delete =>
    let (ok,ys) := s.remove k
    storeMap obj ys
    return .boolean ok
  | .iter kind => iterator r obj kind
  | .forEach => indexedEach mapIndex (fun _ val => val) obj k v
  | .get => return (s.read k).getD .undefined
  | .getOrInsert =>
    let (out,ys) := s.reserve k v
    storeMap obj ys
    return out
  | .getOrInsertComputed => indexedCompute obj s k v
  | .has => return .boolean (s.has k)
  | .set => storeMap obj (s.put k v); return recv
  | .size => return .number (Number.ofInt s.live)

def setMethodIndexed (iterator : Realm → ObjectId → Bool → Program Value)
    (r : Realm) (method : SetMethod) (recv : Value) (args : List Value) :
    Program Value := do
  let obj ← requireObject recv
  let s ← setIndexData obj
  let k := argument args 0
  match method with
  | .add => storeSet obj (s.put k ()); return recv
  | .clear => storeSet obj s.clear; return .undefined
  | .delete =>
    let (ok,ys) := s.remove k
    storeSet obj ys
    return .boolean ok
  | .iter pairs => iterator r obj pairs
  | .forEach => indexedEach setIndexData (fun val _ => val) obj k (argument args 1)
  | .has => return .boolean (s.has k)
  | .size => return .number (Number.ofInt s.live)
  | .combine op => setCombine r obj op k

@[csimp] theorem setMethodWith_eq : setMethodWith = setMethodIndexed := by
  funext iterator r method recv args
  unfold setMethodWith setMethodIndexed
  apply underBind; intro obj
  rw [setIndex_bind]
  apply underBind; intro s
  cases method <;>
    simp only [Storage.put_eq,Storage.clear_eq,Storage.remove_eq,Storage.live_eq,Storage.has_eq,
      CollectionKeys.set_add,CollectionKeys.set_has,eachSet] <;> rfl

@[csimp] theorem mapMethodWith_eq : mapMethodWith = mapMethodIndexed := by
  funext iterator r method recv args
  unfold mapMethodWith mapMethodIndexed
  apply underBind; intro obj
  rw [mapIndex_bind]
  apply underBind; intro s
  cases method <;>
    simp only [Storage.put_eq,Storage.clear_eq,Storage.remove_eq,Storage.live_eq,Storage.has_eq,
      Storage.reserve_eq,Storage.read_eq,eachMap] <;> try rfl
  unfold indexedCompute
  apply underBind; intro flag
  simp only [Storage.read_eq,Storage.put_eq,mapIndex_bind,getOrInsertComputed]
  cases flag <;> cases lookup (argument args 0) s.view <;> rfl

end Ecma262.Runtime
