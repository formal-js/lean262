module

public import Ecma262.Text

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime

/-- Annex B.2.2. The two trim aliases reuse the corresponding standard function. -/
inductive LegacyStringMethod where
  | substr | anchor | big | blink | bold | fixed | fontcolor | fontsize
  | italics | link | small | strike | sub | sup
  deriving DecidableEq

namespace LegacyStringMethod

def all : List LegacyStringMethod :=
  [.substr, .anchor, .big, .blink, .bold, .fixed, .fontcolor, .fontsize,
   .italics, .link, .small, .strike, .sub, .sup]

theorem listed (op : LegacyStringMethod) : op ∈ all := by cases op <;> decide

def arity : LegacyStringMethod → Nat
  | .substr => 2
  | .anchor | .fontcolor | .fontsize | .link => 1
  | _ => 0

private def ascii (s : String) (_ : s.toList.all (·.toNat < 128) := by decide)
    (h : s.toList.length < 2^53 := by decide) : JSString :=
  ⟨s.toList.map (fun c => Fin.ofNat 65536 c.toNat), by simpa using h⟩

def name : LegacyStringMethod → JSString
  | .substr => ascii "substr"
  | .anchor => ascii "anchor"
  | .big => ascii "big"
  | .blink => ascii "blink"
  | .bold => ascii "bold"
  | .fixed => ascii "fixed"
  | .fontcolor => ascii "fontcolor"
  | .fontsize => ascii "fontsize"
  | .italics => ascii "italics"
  | .link => ascii "link"
  | .small => ascii "small"
  | .strike => ascii "strike"
  | .sub => ascii "sub"
  | .sup => ascii "sup"

end LegacyStringMethod
end Ecma262.Runtime
