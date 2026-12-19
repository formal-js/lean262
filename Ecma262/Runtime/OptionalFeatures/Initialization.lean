module

public import Ecma262.Runtime.OptionalFeatures.Choice

@[expose] public section

namespace Ecma262.Runtime.OptionalFeatures
open Conformance

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {p : Profile} {wanted : Feature → Bool}

/-- Equality of the effective choices need not be equality of the
configuration. Browser overrides and the shorthand Date switch are
two independent sources of non-uniqueness. -/
def Agrees (p : Profile) (wanted : Feature → Bool) : Prop :=
  ∀ f, enabled p f = (p.realm.browser || wanted f)

theorem Agrees.globals (same : Agrees p wanted) :
    globalFunctions p.realm.browser p.hooks.legacyBuiltins =
      globalFunctions p.realm.browser (annex wanted) := by
  have a : (p.realm.browser || p.hooks.legacyBuiltins.escape) =
      (p.realm.browser || (annex wanted).escape) := same .escape
  have b : (p.realm.browser || p.hooks.legacyBuiltins.unescape) =
      (p.realm.browser || (annex wanted).unescape) := same .unescape
  simp only [globalFunctions,a,b]

theorem Agrees.bindings (same : Agrees p wanted) (thisValue : ObjectId) :
    setDefaultGlobalBindings p.realm thisValue p.hooks.legacyBuiltins p.hooks.sharedAccess =
      setDefaultGlobalBindings p.realm thisValue (annex wanted) p.hooks.sharedAccess := by
  simp only [setDefaultGlobalBindings,same.globals]

theorem Agrees.regexp (same : Agrees p wanted) :
    installRegExp p.realm p.hooks.legacyBuiltins = installRegExp p.realm (annex wanted) := by
  have a : (p.realm.browser || p.hooks.legacyBuiltins.compile) =
      (p.realm.browser || (annex wanted).compile) := same .compile
  simp only [installRegExp,a]

theorem Agrees.strings (same : Agrees p wanted) :
    installString p.realm p.hooks.legacyBuiltins = installString p.realm (annex wanted) := by
  have a : (p.realm.browser || p.hooks.legacyBuiltins.trimLeft) =
      (p.realm.browser || (annex wanted).trimLeft) := same .trimLeft
  have b : (p.realm.browser || p.hooks.legacyBuiltins.trimRight) =
      (p.realm.browser || (annex wanted).trimRight) := same .trimRight
  have d (op : LegacyStringMethod) : (p.realm.browser || p.hooks.legacyBuiltins.strings op) =
      (p.realm.browser || (annex wanted).strings op) := same (.string op)
  simp only [installString,a,b,d]

theorem Agrees.date (same : Agrees p wanted) :
    installDate p.realm (p.realm.browser || p.oldDate) p.hooks.legacyBuiltins =
      installDate p.realm (p.realm.browser || false) (annex wanted) := by
  have a : ((p.realm.browser || p.oldDate) || p.hooks.legacyBuiltins.toGMTString) =
      ((p.realm.browser || false) || (annex wanted).toGMTString) := by
    rw [Bool.or_assoc,Bool.or_false]
    exact same .toGMTString
  have b (test : Bool) :
      ((p.realm.browser || p.oldDate) ||
        (if test then p.hooks.legacyBuiltins.getYear else p.hooks.legacyBuiltins.setYear)) =
      ((p.realm.browser || false) ||
        (if test then (annex wanted).getYear else (annex wanted).setYear)) := by
    rw [Bool.or_assoc,Bool.or_false]
    cases test
    · exact same .setYear
    · exact same .getYear
  simp only [installDate,a,b]

theorem Agrees.weak (same : Agrees p wanted) (k : WeakKind) :
    installWeak p.realm k p.hooks.weakRefConstructor = installWeak p.realm k (wanted .weak) := by
  have test : (p.realm.browser || p.hooks.weakRefConstructor) =
      (p.realm.browser || wanted .weak) := same .weak
  simp only [installWeak,weakConstructorPresent,Bool.or_assoc,test]

theorem Agrees.core (same : Agrees p wanted) :
    createCoreIntrinsics p.realm (p.realm.browser || p.proto) (p.realm.browser || p.accessors)
        p.oldDate p.hooks.legacyBuiltins p.hooks.weakRefConstructor =
      createCoreIntrinsics p.realm (p.realm.browser || wanted .proto)
        (p.realm.browser || wanted .accessors) false (annex wanted) (wanted .weak) := by
  have a : (p.realm.browser || p.proto) = (p.realm.browser || wanted .proto) := same .proto
  have b : (p.realm.browser || p.accessors) = (p.realm.browser || wanted .accessors) := same .accessors
  simp only [createCoreIntrinsics,a,b,same.globals,same.regexp,same.strings,same.date,same.weak]

theorem Agrees.initialize (same : Agrees p wanted) :
    p.initialize = (choose p wanted).initialize := by
  simp only [Profile.initialize,choose,initializeHostDefinedRealm,RealmHooks.prepare,RealmHooks.makeGlobal,RealmHooks.makeThis,
    same.core,same.bindings]

theorem canonical (p : Profile) : p.initialize = (choose p (enabled p)).initialize := by
  apply Agrees.initialize
  intro f
  simp only [enabled,←Bool.or_assoc,Bool.or_self]

theorem browser_initializer (p : Profile) (web : p.realm.browser = true) (wanted : Feature → Bool) :
    p.initialize = (choose p wanted).initialize := by
  apply Agrees.initialize
  intro f
  simp only [enabled,web,Bool.true_or]

theorem same_behavior (same : Agrees p wanted) (δ : Dispatch) (h h' : Heap) (out : Outcome Unit) :
    Runs δ h p.initialize h' out ↔ Runs δ h (choose p wanted).initialize h' out := by
  rw [same.initialize]

end Ecma262.Runtime.OptionalFeatures
