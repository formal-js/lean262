module

public import Ecma262.Values

@[expose] public section

namespace Ecma262.Runtime.Sort

/-- An occurrence, including repeated occurrences of the same value, has its
own original index. The inverse map reads the list in its new order. -/
structure Permutation (n : Nat) where
  position : Fin n → Fin n
  original : Fin n → Fin n
  left : ∀ i, original (position i) = i
  right : ∀ i, position (original i) = i

/-- Default comparisons retain both ToString results for the extra
implementation-defined order condition. -/
structure Observation where
  number : Number
  strings : Option (JSString × JSString) := none

structure Event (n : Nat) where
  x : Fin n
  y : Fin n
  result : Observation

inductive Decision (n : Nat) where
  | compare (x y : Fin n)
  | finish (π : Permutation n)

end Ecma262.Runtime.Sort
