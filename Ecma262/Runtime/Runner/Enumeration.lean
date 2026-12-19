module

public import Ecma262.Runtime.EnumerationPolicy

@[expose] public section

namespace Ecma262.Runtime.Runner
open Enumeration

/-- Follow the actual ordinary prototype links until null or the first
exempt exotic. A missing record is not an exempt exotic. -/
def guardAt (lookup : ObjectId → Option View) (root : ObjectId) :
    Nat → Option {guard : Guard // Initial lookup root guard}
  | 0 => none
  | fuel+1 => do
    match found : lookup root with
    | none => none
    | some v =>
      if exempt : v.exceptional then return ⟨.varying,.exempt found exempt⟩
      else
        have ordinary := Bool.eq_false_iff.mpr exempt
        match proto : v.base.prototype with
        | none =>
          return ⟨.watch root [],rfl,.link (path := some []) found ordinary (by rw [proto]; exact .root)⟩
        | some parent =>
          match ← guardAt lookup parent fuel with
          | ⟨.varying,bad⟩ =>
            return ⟨.varying,.link (path := none) found ordinary (by rw [proto]; exact bad)⟩
          | ⟨.watch o more,ok⟩ =>
            return ⟨.watch root (parent::more),rfl,.link (path := some (parent::more)) found ordinary (by rw [proto]; exact ok.2)⟩

theorem guardAt_agrees {lookup : ObjectId → Option View} {root : ObjectId}
    (found : {guard : Guard // Initial lookup root guard})
    (expected : Initial lookup root other) : found.val = other :=
  found.property.unique expected

end Ecma262.Runtime.Runner
