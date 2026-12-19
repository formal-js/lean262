module

public import Ecma262.Grammar.Chart.Source
public import Ecma262.Grammar.Literal

@[expose] public section

namespace Ecma262.Grammar.Chart

namespace Native

/-- One implementation-defined choice of source text. The spelling of
[[InitialName]] is inserted verbatim, including accessor prefixes, spaces
and brackets. In the absence of a name, choose the anonymous form. -/
def spelling (name : Option JSString) : Units :=
  [102,117,110,99,116,105,111,110,32] ++ (name.getD JSString.empty).val ++
    [40,41,32,123,32,91,110,97,116,105,118,101,32,99,111,100,101,93,32,125]

/-- The entire text is parsed at the NativeFunction goal. No automatic
semicolon insertion is needed for the chosen framing. Compare the
actual matched span, including trivia between the accessor and the
property name, with the original UTF-16 units. -/
def check (name : Option JSString) (s : JSString) (fuel : Nat) :
    Option {tree : Node //
      ASI.RefinedText {} .NativeFunction [] (UTF16.stringToCodePoints s) tree ∧
      nativeName tree = (name.getD JSString.empty).val} := do
  let some parsed ← (readSource {} .NativeFunction [] (by decide)
    (UTF16.stringToCodePoints s) fuel .direct).toOption | none
  if ok : nativeName parsed.val = (name.getD JSString.empty).val then
    return ⟨parsed.val,parsed.property,ok⟩
  else none

theorem valid {name : Option JSString} {s : JSString} {tree : Node}
    (derivation : ASI.RefinedText {} .NativeFunction [] (UTF16.stringToCodePoints s) tree)
    (span : nativeName tree = (name.getD JSString.empty).val) :
    NativeRepresentation name s := by
  refine ⟨{},tree,derivation.derivation,?_⟩
  rintro n rfl
  exact span

end Native

/-- A miss, including a failed length bound or exhausted chart search,
is inconclusive. The caller must respect any earlier representation
chosen for this particular function. -/
def nativeText (name : Option JSString) (fuel : Nat) :
    Option {s : JSString // NativeRepresentation name s} := do
  let s ← fromUnits (Native.spelling name)
  let tree ← Native.check name s fuel
  return ⟨s,Native.valid tree.property.1 tree.property.2⟩

end Ecma262.Grammar.Chart
