module

public import Ecma262.Runtime.Conformance

@[expose] public section

namespace Ecma262.Runtime.OptionalFeatures
open Conformance

/-- One choice per optional property or inseparable group. The two
__proto__ accessors form a single property. The four methods below the
legacy accessor heading form another single choice. In contrast, each
Annex B.2 property has its own selector. -/
inductive Feature where
  | proto | accessors | weak
  | escape | unescape
  | string (op : LegacyStringMethod)
  | trimLeft | trimRight
  | getYear | setYear | toGMTString
  | compile
  deriving DecidableEq

def all : List Feature :=
  [.proto,.accessors,.weak,.escape,.unescape] ++ LegacyStringMethod.all.map .string ++
    [.trimLeft,.trimRight,.getYear,.setYear,.toGMTString,.compile]

theorem complete : all.length = 25 ∧ all.Nodup ∧ ∀ f, f ∈ all := by
  refine ⟨rfl,by decide,?_⟩
  intro f
  cases f with
  | string op => cases op <;> decide
  | _ => decide

def request (p : Profile) : Feature → Bool
  | .proto => p.proto
  | .accessors => p.accessors
  | .weak => p.hooks.weakRefConstructor
  | .escape => p.hooks.legacyBuiltins.escape
  | .unescape => p.hooks.legacyBuiltins.unescape
  | .string op => p.hooks.legacyBuiltins.strings op
  | .trimLeft => p.hooks.legacyBuiltins.trimLeft
  | .trimRight => p.hooks.legacyBuiltins.trimRight
  | .getYear => p.oldDate || p.hooks.legacyBuiltins.getYear
  | .setYear => p.oldDate || p.hooks.legacyBuiltins.setYear
  | .toGMTString => p.oldDate || p.hooks.legacyBuiltins.toGMTString
  | .compile => p.hooks.legacyBuiltins.compile

def enabled (p : Profile) (f : Feature) : Bool := p.realm.browser || request p f

def annex (wanted : Feature → Bool) : LegacyBuiltins where
  escape := wanted .escape
  unescape := wanted .unescape
  strings := fun op => wanted (.string op)
  trimLeft := wanted .trimLeft
  trimRight := wanted .trimRight
  getYear := wanted .getYear
  setYear := wanted .setYear
  toGMTString := wanted .toGMTString
  compile := wanted .compile

/-- Keep the same realm, host, parser, sort policy, shared access, and
host callbacks. Express the Date group by individual properties. -/
def choose (p : Profile) (wanted : Feature → Bool) : Profile :=
  {p with
    hooks := {p.hooks with legacyBuiltins := annex wanted, weakRefConstructor := wanted .weak}
    proto := wanted .proto
    accessors := wanted .accessors
    oldDate := false}

theorem chosen (p : Profile) (wanted : Feature → Bool) (f : Feature) :
    request (choose p wanted) f = wanted f := by cases f <;> rfl

theorem unchanged (p : Profile) (wanted : Feature → Bool) :
    (choose p wanted).dispatch = p.dispatch ∧ (choose p wanted).features = p.features ∧
    (choose p wanted).hooks.sharedAccess = p.hooks.sharedAccess := ⟨rfl,rfl,rfl⟩

theorem independent (p : Profile) (outside : p.realm.browser = false)
    (wanted : Feature → Bool) : enabled (choose p wanted) = wanted := by
  funext f
  simp only [enabled,chosen,show (choose p wanted).realm = p.realm from rfl,outside,Bool.false_or]

theorem individually (p : Profile) (outside : p.realm.browser = false) (f : Feature) (on : Bool) :
    ∃ q : Profile, q.realm = p.realm ∧ q.dispatch = p.dispatch ∧ q.features = p.features ∧
      enabled q f = on ∧ ∀ g, g ≠ f → enabled q g = enabled p g := by
  let wanted := fun g => if g = f then on else enabled p g
  refine ⟨choose p wanted,rfl,rfl,rfl,?_,?_⟩
  · rw [independent p outside]
    exact ite_eq_left rfl
  · intro g other
    rw [independent p outside]
    exact ite_eq_right other

theorem browser (p : Profile) (web : p.realm.browser = true) :
    (∀ f, enabled p f = true) ∧ p.features.annexB = true ∧
    p.features.catchVariables = true ∧ p.features.callTargets = true ∧
    p.realm.options.web.enabled = true :=
  ⟨fun _ => by simp only [enabled,web,Bool.true_or],p.browser_features web⟩

theorem date_group (p : Profile) (on : p.oldDate = true) :
    enabled p .getYear = true ∧ enabled p .setYear = true ∧ enabled p .toGMTString = true := by
  simp only [enabled,request,on,Bool.true_or,Bool.or_true,and_self]

end Ecma262.Runtime.OptionalFeatures
