module

public import Ecma262.Comparison

@[expose] public section

namespace Ecma262.Collections
abbrev Entries (α : Type) := List (Option (Value × α))
abbrev MapData := Entries Value
abbrev SetData := Entries Unit
def canon := Value.canonicalizeKeyedCollectionKey

def lookup (key : Value) : Entries α → Option α
  | [] => none
  | none :: xs => lookup key xs
  | some (k,v) :: xs => if k = canon key then some v else lookup key xs

def has (xs : Entries α) (key : Value) := (lookup key xs).isSome
def size (xs : Entries α) := xs.countP Option.isSome
def sizeValue (xs : Entries α) := Number.ofInt (size xs)

def put (key : Value) (v : α) : Entries α → Entries α
  | [] => [some (canon key,v)]
  | none :: xs => none :: put key v xs
  | some (k,w) :: xs => if k = canon key then some (k,v) :: xs
                         else some (k,w) :: put key v xs

def delete (key : Value) : Entries α → Bool × Entries α
  | [] => (false,[])
  | none :: xs => let (ok,ys) := delete key xs; (ok, none :: ys)
  | some (k,w) :: xs =>
    if k = canon key then (true,none :: xs)
    else let (ok,ys) := delete key xs; (ok,some (k,w) :: ys)

def clear (xs : Entries α) : Entries α := xs.map fun _ => none

def mapGet (xs : MapData) (key : Value) := (lookup key xs).getD .undefined
def getOrInsert (xs : MapData) (key v : Value) : Value × MapData :=
  match lookup key xs with
  | some w => (w,xs)
  | none => (v,xs ++ [some (canon key,v)])

/-- The callback can mutate the map, so the final search uses its returned state. -/
inductive Computed (key : Value) where
  | hit (v : Value)
  | invoke (arg : Value) (resumeWith : MapData → Value → Value × MapData)

def getOrInsertComputed (xs : MapData) (key : Value) (callable : Bool) : Result (Computed key) :=
  if !callable then .error .typeError else
  match lookup key xs with
  | some v => .ok (.hit v)
  | none => .ok (.invoke (canon key) (fun after v => (v, put key v after)))

def setIndex (xs : SetData) (key : Value) :=
  xs.findIdx? fun a => a.any (fun item => decide (item.1 = canon key))
def setHas (xs : SetData) (key : Value) := (setIndex xs key).isSome
def setAdd (xs : SetData) (key : Value) : SetData :=
  if setHas xs key then xs else xs ++ [some (canon key,())]

/-- A cursor stores an index instead of a snapshot. Holes left by clear and
delete stay in the list. A finished generator cannot restart after an append. -/
inductive Cursor where | active (index : Nat) | finished
  deriving DecidableEq
def scan (i : Nat) : Entries α → Option (Value × α) × Cursor
  | [] => (none,.finished)
  | none :: xs => scan (i+1) xs
  | some item :: _ => (some item,.active (i+1))
def next (xs : Entries α) : Cursor → Option (Value × α) × Cursor
  | .finished => (none,.finished)
  | .active i => scan i (xs.drop i)

inductive IterKind where | key | value | pair
inductive Yield where | item (v : Value) | array (a b : Value)
def mapNext (kind : IterKind) (xs : MapData) (i : Cursor) : Option Yield × Cursor :=
  let (entry,j) := next xs i
  (entry.map (fun (k,v) => match kind with
     | .key => .item k | .value => .item v | .pair => .array k v),j)
def setNext (pairs : Bool) (xs : SetData) (i : Cursor) : Option Yield × Cursor :=
  let (entry,j) := next xs i
  (entry.map (fun (k,_) => if pairs then .array k k else .item k),j)

/-- Finite callback traces, including abrupt exits. The callback relation
contains argument values, before/after state and a possible thrown value. -/
inductive Visits (interpret : Value → α → Value) (receiver : ObjectId)
    (callback : List Value → Entries α → Entries α → Option Value → Prop) :
    Entries α → Cursor → Entries α → Option Value → Prop where
  | done (h : next xs i = (none,.finished)) : Visits interpret receiver callback xs i xs none
  | fail (h : next xs i = (some (k,v),j))
      (thrown : callback [interpret k v,k,.object receiver] xs ys (some e)) :
      Visits interpret receiver callback xs i ys (some e)
  | more (h : next xs i = (some (k,v),j))
      (ok : callback [interpret k v,k,.object receiver] xs ys none)
      (tail : Visits interpret receiver callback ys j zs result) :
      Visits interpret receiver callback xs i zs result

theorem lookup_put (xs : Entries α) (key : Value) (v : α) :
    lookup key (put key v xs) = some v := by
  induction xs with
  | nil => simp [put, lookup]
  | cons a xs ih =>
    rcases a with _ | ⟨k,w⟩
    · exact ih
    · by_cases h : k = canon key <;> simp [put,lookup,h,ih]

theorem lookup_other (xs : Entries α) (a b : Value) (v : α)
    (h : canon a ≠ canon b) : lookup b (put a v xs) = lookup b xs := by
  induction xs with
  | nil => simp [put, lookup, h]
  | cons entry xs ih =>
    rcases entry with _ | ⟨k,w⟩
    · exact ih
    · by_cases he : k = canon a <;> simp [put,lookup,he,h,ih]

theorem delete_preserves_slots (xs : Entries α) (key : Value) :
    (delete key xs).2.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with _ | ⟨k,w⟩
    · simp [delete, ih]
    · by_cases h : k = canon key <;> simp [delete,h,ih]

theorem cleared (xs : Entries α) (key : Value) : lookup key (clear xs) = none := by
  induction xs <;> simp_all [clear,lookup]

theorem reinsert_after_clear (xs : Entries α) (key : Value) (v : α) :
    put key v (clear xs) = clear xs ++ [some (canon key,v)] := by
  induction xs <;> simp_all [clear,put]

inductive Cardinality where | finite (n : Nat) | infinity
def Cardinality.ge (s : Cardinality) (n : Nat) : Bool :=
  match s with | .infinity => true | .finite m => decide (m ≥ n)
def Cardinality.le (s : Cardinality) (n : Nat) : Bool :=
  match s with | .infinity => false | .finite m => decide (m ≤ n)

structure SetRecord where
  object : ObjectId
  size : Cardinality
  hasMethod : ObjectId
  keysMethod : ObjectId

def callableProperty (o : ObjectId) (key : JSString) : Eval ObjectId := do
  let v ← Eval.get o (.str key) .done
  if let .object f := v then
    if ← Eval.callable f .done then return f
  .raise .typeError

def getSetRecord (cfg : RealmOptions) (obj : Value) : Eval SetRecord := do
  let .object o := obj | .raise .typeError
  let raw ← Eval.get o (.str ⟨[115,105,122,101],by decide⟩) .done
  let n ← toNumber cfg raw
  if n.isNaN then return ← .raise .typeError
  if n = .inf true ∨ n.intForBits < 0 then return ← .raise .rangeError
  let sz := if n = .inf false then Cardinality.infinity else Cardinality.finite n.intForBits.toNat
  let h ← callableProperty o ⟨[104,97,115],by decide⟩
  let k ← callableProperty o ⟨[107,101,121,115],by decide⟩
  return ⟨o,sz,h,k⟩

/-- The seven set operations, after GetSetRecord. The machine requests
one observable action at a time. The receiver is read afresh at each step. -/
inductive SetOp where
  | difference | intersection | disjoint | subset | superset | symmetricDifference | union
  deriving DecidableEq
inductive Walk where | difference | intersection | disjoint | subset
inductive Keys where | difference | intersection | disjoint | superset | symmetricDifference | union
inductive Stage (ι : Type) where
  | walk (op : Walk) (i : Cursor) (result : SetData)
  | iterate (it : ι) (op : Keys) (result : SetData)
  | closeFalse (it : ι)
  | flag (b : Bool)
  | newSet (data : SetData)

inductive Action (ι : Type) where
  | getIterator (after : ι → SetData → Stage ι)
  | has (key : Value) (after : Bool → Stage ι)
  | stepIterator (it : ι) (after : SetData → Option Value → Stage ι)
  | closeIterator (it : ι) (after : Stage ι)
  | returnFlag (v : Bool)
  | createSet (xs : SetData)

def start (op : SetOp) (xs : SetData) (other : Cardinality) : Stage ι ⊕ Action ι :=
  let small := other.ge (size xs)
  match op with
  | .difference => if small then .inl (.walk .difference (.active 0) xs)
                   else .inr (.getIterator (fun it _ => .iterate it .difference xs))
  | .intersection => if small then .inl (.walk .intersection (.active 0) [])
                     else .inr (.getIterator (fun it _ => .iterate it .intersection []))
  | .disjoint => if small then .inl (.walk .disjoint (.active 0) [])
                 else .inr (.getIterator (fun it _ => .iterate it .disjoint []))
  | .subset => .inl (if small then .walk .subset (.active 0) [] else .flag false)
  | .superset => if other.le (size xs) then .inr (.getIterator (fun it _ => .iterate it .superset []))
                 else .inl (.flag false)
  | .union => .inr (.getIterator (fun it => .iterate it .union))
  | .symmetricDifference => .inr (.getIterator (fun it => .iterate it .symmetricDifference))

def afterKey (it : ι) (op : Keys) (out current : SetData) (v : Option Value) : Stage ι :=
  match v with
  | none => match op with
    | .disjoint | .superset => .flag true
    | _ => .newSet out
  | some k =>
    let present := setHas current k
    match op with
    | .union => .iterate it op (setAdd out k)
    | .difference => .iterate it op (delete k out).2
    | .intersection => .iterate it op (if present then setAdd out k else out)
    | .symmetricDifference => .iterate it op (if present then (delete k out).2 else setAdd out k)
    | .disjoint => if present then .closeFalse it else .iterate it op out
    | .superset => if present then .iterate it op out else .closeFalse it

def advance (current : SetData) : Stage ι → Action ι
  | .flag b => .returnFlag b
  | .newSet result => .createSet result
  | .closeFalse it => .closeIterator it (.flag false)
  | .iterate it op out => .stepIterator it (afterKey it op out)
  | .walk op i out =>
    let source := match op with | .difference => out | _ => current
    match next source i with
    | (none,_) => match op with
      | .difference | .intersection => .createSet out
      | .disjoint | .subset => .returnFlag true
    | (some (k,_),j) => .has k fun yes =>
      match op with
      | .difference => .walk op j (if yes then (delete k out).2 else out)
      | .intersection => .walk op j (if yes then setAdd out k else out)
      | .disjoint => if yes then .flag false else .walk op j out
      | .subset => if yes then .walk op j out else .flag false

end Ecma262.Collections
