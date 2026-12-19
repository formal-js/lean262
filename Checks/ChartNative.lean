import Ecma262.Grammar.Chart.Native

namespace Checks.ChartNative
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Chart

section
variable {name : Option JSString} {fuel : Nat} {out : JSString}

/-- A successful witness has a fully refined syntax tree and agrees
with the input even when that input was an explicit empty name. -/
theorem exact_source (found : (nativeText name fuel).map Subtype.val = some out) :
    out.val = Native.spelling name ∧
      ∃ tree, ASI.RefinedText {} .NativeFunction [] (UTF16.stringToCodePoints out) tree ∧
        nativeName tree = (name.getD JSString.empty).val := by
  unfold nativeText at found
  cases s : fromUnits (Native.spelling name) with
  | none => simp [s] at found
  | some src =>
    cases parsed : Native.check name src fuel with
    | none => simp [s,parsed] at found
    | some tree =>
      simp [s,parsed] at found
      subst out
      refine ⟨?_,tree.val,tree.property⟩
      unfold fromUnits at s
      split at s <;> cases s
      rfl

theorem budget_independent
    (a : (nativeText name first).map Subtype.val = some x)
    (b : (nativeText name second).map Subtype.val = some y) : x = y :=
  Subtype.ext ((exact_source a).1.trans (exact_source b).1.symm)

/-- No two distinct initial strings can have the same chosen text. -/
theorem distinguishes_names
    (a : (nativeText (some x) first).map Subtype.val = some out)
    (b : (nativeText (some y) second).map Subtype.val = some out) : x = y := by
  have eq := (exact_source a).1.symm.trans (exact_source b).1
  apply Subtype.ext
  simpa [Native.spelling] using eq

end

private def units (s : String) : Units :=
  s.toList.flatMap fun c => UTF16.encode ⟨c.toNat,by
    have h := c.valid
    unfold UInt32.isValidChar Nat.isValidChar at h
    change c.val.toNat < 1114112
    omega⟩

private def named (n : String) (fuel : Nat := 200000) : Option Units := do
  let name ← fromUnits (units n)
  return (← nativeText (some name) fuel).val.val

private def accepts (n : String) := named n == some (units ("function " ++ n ++ "() { [native code] }"))

private def portions (n : String) : Option (Bool × Bool) := do
  let name ← fromUnits (units n)
  let text ← fromUnits (Native.spelling (some name))
  let tree ← Native.check (some name) text 200000
  let children := tree.val.children.map Node.symbol
  return (children.contains (some .NativeFunctionAccessor),children.contains (some .PropertyName))

#guard (nativeText none 200000).map (fun x => x.val.val) == some (units "function () { [native code] }")
#guard accepts ""
#guard accepts "Array"
#guard accepts "for"
#guard accepts "get byteLength"
#guard accepts "set __proto__"
#guard accepts "[Symbol.iterator]"
#guard accepts "get [Symbol.species]"
#guard accepts "set [Symbol.toStringTag]"
#guard accepts "get  x"
#guard accepts "λ"
#guard accepts "𐐀"
#guard accepts "'a b'"

-- The ambiguous identifiers get and set can be ordinary property names.
#guard portions "get" == some (false,true)
#guard portions "set" == some (false,true)
#guard portions "get size" == some (true,true)
#guard portions "" == some (false,false)

-- A failed name comparison or exhausted chart cannot certify a result.
#guard named "Array" 0 == none
#guard named " Array" == none
#guard named "Array " == none
#guard named "not a property name" == none
#guard (nativeText (some ⟨[0xd800],by decide⟩) 200000).isNone
#guard (nativeText (some ⟨[39,0xd800,39],by decide⟩) 200000).isSome

end Checks.ChartNative
