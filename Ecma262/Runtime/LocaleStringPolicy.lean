module

public import Ecma262.Text
public import Ecma262.Number

@[expose] public section

namespace Ecma262.Runtime

/-- A strict comparison may encode any nonzero binary64 magnitude,
including infinity. Its sign comes from the ordering of the keys. -/
inductive LocaleMagnitude where
  | finite (m : Magnitude) (nonzero : m ≠ 0)
  | infinity

def LocaleMagnitude.one : LocaleMagnitude :=
  .finite ⟨1023 * 2^52,by decide⟩ (by decide)

def LocaleMagnitude.signed (negative : Bool) : LocaleMagnitude → Number
  | .finite m _ => .finite negative m
  | .infinity => .inf negative

/-- A host language rule sees the original preceding code points in reverse
order and the following points in forward order. None means no conflict
with Unicode default casing. Some [] deletes the current point. -/
abbrev LocaleCaseRule :=
  List CodePoint → CodePoint → List CodePoint → Option (List CodePoint)

inductive LocaleCasing where
  | root
  | turkic
  | lithuanian
  | tailored (lower upper : LocaleCaseRule)

/-- The current non-402 host locale. Keys are computed from canonically
decomposed text. Lexicographic order on finite lists of natural weights
gives a total order on collation classes. The host may assign equal keys
to further pairs of strings. Numeric result magnitudes may depend on the
original spellings. The sign of zero is configurable for noncanonical ties. -/
structure LocaleStringPolicy where
  sortKey : List CodePoint → List Nat := fun xs => xs.map Fin.val
  magnitude : JSString → JSString → LocaleMagnitude := fun _ _ => .one
  negativeTie : JSString → JSString → Bool := fun _ _ => false
  casing : LocaleCasing := .root

end Ecma262.Runtime
