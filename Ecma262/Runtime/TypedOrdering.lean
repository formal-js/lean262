module

public import Ecma262.Runtime.Sort

@[expose] public section

namespace Ecma262.Runtime.TypedFn

/-- The default numeric ordering places all NaNs after the other numbers.
It also orders the two zero representations. -/
def compareNumbers (x y : Number) : Number := Id.run do
  if x.isNaN && y.isNaN then return .zero
  if x.isNaN then return .one
  if y.isNaN then return Number.one.unaryMinus
  if x.lessThan y == some true then return Number.one.unaryMinus
  if y.lessThan x == some true then return .one
  if x == .negZero && y == .zero then return Number.one.unaryMinus
  if x == .zero && y == .negZero then return .one
  return .zero

def compareTypedArrayElements (r : Realm) (x y comparator : Value) : Program Number := do
  if comparator ≠ .undefined then
    let n ← interpret (toNumber r.options (← call comparator .undefined [x,y]))
    return if n.isNaN then .zero else n
  match x,y with
  | .number a,.number b => return compareNumbers a b
  | .bigint a,.bigint b =>
    if a < b then return Number.one.unaryMinus
    if a > b then return .one
    return .zero
  | _,_ => required none

def compareObserved (r : Realm) (comparator : Value) : Sort.Comparison :=
  fun x y => do return ⟨← compareTypedArrayElements r x y comparator,none⟩

end Ecma262.Runtime.TypedFn
