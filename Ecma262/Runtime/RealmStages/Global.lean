module

public import Ecma262.Runtime.RealmStages.Remaining

@[expose] public section

namespace Ecma262.Runtime.RealmStages
open Segment

set_option maxRecDepth 8192

/-- Register this realm, then push its initial execution context, retaining
all previously active contexts. -/
def entered (r : Realm) (h : Heap) : Heap :=
  { h with
    realms := fun i => if i = r.identity then some r else h.realms i
    templates := fun i s => if i = r.identity then none else h.templates i s
    importHistory := fun ref => if ref = .realm r.identity then {} else h.importHistory ref
    randomCounts := fun i => if i = r.identity then 0 else h.randomCounts i
    contexts := {realm := r} :: h.contexts }

def enter (r : Realm) : Segment r Unit where
  program := do
    Program.issue (.registerRealm r)
    let stack ← Program.issue .contexts
    Program.issue (.replaceContexts ({realm := r} :: stack))
  search := fun s => if (s.heap.realms r.identity).isNone then
    some ((),⟨entered r s.heap,s.next⟩) else none
  sound := by
    intro s t a clear ok
    split at ok
    next fresh =>
      cases ok
      exact ⟨clear,.step (.registerRealm (Option.isNone_iff_eq_none.mp fresh) rfl)
        (.step .contexts (.step .replaceContexts .done))⟩
    · contradiction

def globalEnvPart (r : Realm) : Segment r Unit where
  program := .issue (.newGlobalEnv r.globalEnv (.create r.globalObject r.globalObject))
  search := fun s =>
    if (s.heap.envs r.globalEnv).isNone then
      let h := {s.heap with envs := fun i =>
        if i = r.globalEnv then some (.global (.create r.globalObject r.globalObject)) else s.heap.envs i, envsBounded := s.heap.envsBounded.update r.globalEnv (.global (.create r.globalObject r.globalObject))}
      some ((),⟨h,s.next⟩)
    else none
  sound := by
    intro s t a clear ok
    split at ok
    next fresh =>
      cases ok
      exact ⟨clear,.step (.newGlobalEnv (Option.isNone_iff_eq_none.mp fresh)) .done⟩
    · contradiction

def globalValuesPart (r : Realm) (thisValue : ObjectId) : Segment r Unit := do
  put r r.globalObject (key "globalThis") (.object thisValue)
  put r r.globalObject (key "Infinity") (.number (.inf false)) false false
  put r r.globalObject (key "NaN") (.number .nan) false false
  put r r.globalObject (key "undefined") .undefined false false

theorem globalValuesPart_eq (r : Realm) (thisValue : ObjectId) :
    (globalValuesPart r thisValue).program = installGlobalValues r thisValue := by
  project_installer [globalValuesPart,installGlobalValues]

def bindings (r : Realm) (thisValue : ObjectId) (extra : LegacyBuiltins)
    (access : SharedAccess) : Segment r Unit := do
  globalValuesPart r thisValue
  put r r.globalObject (key "eval") (.object r.evalFunction)
  for (name,_,op) in globalFunctions r.browser extra do
    put r r.globalObject (.str name) (.object (r.globalFunction op))
  for (name,obj) in globalConstructors r access do put r r.globalObject (.str name) (.object obj)
  for i in Intrinsic.others do
    let (name,obj) := i.binding r
    put r r.globalObject (.str name) (.object obj)

theorem bindings_eq (r : Realm) (thisValue : ObjectId) (extra : LegacyBuiltins)
    (access : SharedAccess) :
    (bindings r thisValue extra access).program =
      setDefaultGlobalBindings r thisValue extra access := by
  project_installer [bindings,setDefaultGlobalBindings,globalValuesPart_eq]

def startup (r : Realm) (extra : LegacyBuiltins) (access : SharedAccess) : Segment r Unit := do
  enter r
  intrinsic r r.globalObject (ordinaryWithSlots (some r.objectProto) [])
  globalEnvPart r
  bindings r r.globalObject extra access
  return ()

theorem startup_eq (r : Realm) (lp la ld wr : Bool) (extra : LegacyBuiltins) (access : SharedAccess) :
    initializeHostDefinedRealm r {legacyBuiltins := extra,weakRefConstructor := wr,sharedAccess := access}
      lp la ld =
    Program.bind (createCoreIntrinsics r (r.browser || lp) (r.browser || la) ld extra wr)
      (fun _ => (startup r extra access).program) := by
  project_installer [initializeHostDefinedRealm,startup,bindings_eq,enter,globalEnvPart,
    Program.bind_assoc,pure_eq]
  rfl

end Ecma262.Runtime.RealmStages
