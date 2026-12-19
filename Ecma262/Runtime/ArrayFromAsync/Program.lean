module

public import Ecma262.Runtime.ArrayFromAsync.Source

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def finish (dest : ObjectId) (n : Nat) : Program Value := do
  set dest lengthKey (.number (Number.ofInt n)) true
  return .object dest

def writeValue (r : Realm) (dest : ObjectId) (mapper recv : Value) (k : Nat)
    (prop : Key) (v : Value) : Program Unit := do
  let mapped ← asyncMapper r mapper recv v k
  createDataPropertyOrThrow dest prop mapped

def copy (r : Realm) (dest input : ObjectId) (mapper recv : Value) (k : Nat) :
    Program Unit := do
  let prop ← indexKey k
  let v ← await r (← get input prop)
  writeValue r dest mapper recv k prop v

def copies (r : Realm) (dest input : ObjectId) (mapper recv : Value) (n : Nat) :
    List Nat → Program Value
  | [] => finish dest n
  | k :: rest => (copy r dest input mapper recv k).bind fun _ =>
    copies r dest input mapper recv n rest

abbrev Result := Nat ⊕ Value

def record (r : Realm) (dest : ObjectId) (it : IteratorRecord) (mapper recv : Value)
    (k : Nat) (prop : Key) (v : Value) : Program Result := do
  ifAbruptCloseAsyncIterator it r (exposeThrow r (writeValue r dest mapper recv k prop v)) (await r)
  return .inl (k+1)

def consume (r : Realm) (dest : ObjectId) (it : IteratorRecord) (mapper recv : Value)
    (k : Nat) (prop : Key) (v : Value) : Program Result := do
  let obj ← requireObject v
  if ← iteratorComplete r obj then
    set dest lengthKey (.number (Number.ofInt k)) true
    return .inr (.object dest)
  let next ← iteratorValue obj
  record r dest it mapper recv k prop next

def iteration (r : Realm) (dest : ObjectId) (it : IteratorRecord) (mapper recv : Value)
    (k : Nat) : Program Result := do
  if k ≥ 2^53 - 1 then
    let err ← thrownValue r (.fault .typeError)
    return ← asyncIteratorClose it r (.error (.thrown err)) (await r)
  let prop ← indexKey k
  let pending ← call it.nextMethod (.object it.iterator)
  let v ← await r pending
  consume r dest it mapper recv k prop v

def cursor (r : Realm) (dest : ObjectId) (it : IteratorRecord) (mapper recv : Value)
    (k : Nat) : Program Value :=
  .repeatFrom k (iteration r dest it mapper recv)

def process (r : Realm) (mapper recv : Value) : Mode → Program Value
  | .iterator dest it => cursor r dest it mapper recv 0
  | .arrayLike dest input n => copies r dest input mapper recv n (List.range n)

variable {r : Realm} {dest input : ObjectId} {it : IteratorRecord}
  {ctor items mapper recv v : Value} {n : Nat}

theorem iterator_code :
    fromAsyncIterator r dest it mapper recv = cursor r dest it mapper recv 0 := rfl

private def loop (r : Realm) (dest input : ObjectId) (mapper recv : Value) (n : Nat)
    (xs : List Nat) : Program Value := do
  for k in xs do
    let prop ← indexKey k
    let v ← await r (← get input prop)
    let mapped ← asyncMapper r mapper recv v k
    createDataPropertyOrThrow dest prop mapped
  set dest lengthKey (.number (Number.ofInt n)) true
  return .object dest

private theorem loop_copies (xs : List Nat) :
    loop r dest input mapper recv n xs = copies r dest input mapper recv n xs := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    unfold loop
    rw [List.forIn_cons,copies,←ih]
    simp only [loop,copy,writeValue,Bind.bind,Program.bind_assoc]
    rfl

theorem array_code :
    (do
      for k in [:n] do
        let prop ← indexKey k
        let v ← await r (← get input prop)
        let mapped ← asyncMapper r mapper recv v k
        createDataPropertyOrThrow dest prop mapped
      set dest lengthKey (.number (Number.ofInt n)) true
      return .object dest : Program Value) =
    copies r dest input mapper recv n (List.range n) := by
  rw [←loop_copies]
  simp only [loop,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.range_eq_range']
  simp

/-- Program equality, not just equality of non-suspending runs. Both
branches keep their exact effect sequence through every saved Await. -/
theorem code :
    arrayFromAsync r ctor items mapper recv =
      Program.bind (prepare r ctor items mapper) (process r mapper recv) := by
  unfold arrayFromAsync prepare validate
  simp only [Bind.bind,Program.bind_assoc]
  split
  case' isTrue =>
    rw [Program.bind_assoc]
    apply congrArg (Program.bind _)
    funext ok
    cases ok
    case false => rfl
  all_goals
    simp only [ite_true,pure,Program.bind,Program.done]
    apply congrArg (Program.bind _)
    funext method
    cases method
    all_goals simp only [Program.bind_assoc]
    · apply congrArg (Program.bind _); funext obj
      apply congrArg (Program.bind _); funext len
      apply congrArg (Program.bind _); funext target
      exact array_code
    · apply congrArg (Program.bind _); funext target
      exact iterator_code

end Ecma262.Runtime.ArrayFromAsync
