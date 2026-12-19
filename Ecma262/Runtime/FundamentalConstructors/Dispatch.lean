module

public import Ecma262.Runtime.FundamentalConstructors.Realm
public import Ecma262.Runtime.DynamicAudit.Success
public import Ecma262.Runtime.Instances

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FundamentalConstructors
open StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h final : Heap} {k : Kind}

/-- The undefined/null case is shared by ordinary calls and direct
construction. The remaining cases perform ToObject, including identity
on an existing object. -/
def direct (r : Realm) (v : Value) : Program ObjectId :=
  if v = .undefined ∨ v = .null then ordinaryObjectCreate (some r.objectProto)
  else toObject r v

def objectResult (p : Program ObjectId) : Program Value := do return .object (← p)

def onCall (k : Kind) (r : Realm) (args : List Value) (opts : ScriptSyntax.Options) : Program Value :=
  let a := argument args 0
  match k with
  | .object => objectResult (direct r a)
  | .function => objectResult (functionConstructor r r.functionConstructor none args opts)
  | .boolean => .done (.boolean (a.toBoolean r.options.web))
  | .symbol => symbolConstructor r a

def onNew (k : Kind) (r : Realm) (args : List Value) (target : ObjectId)
    (opts : ScriptSyntax.Options) : Program ObjectId :=
  let a := argument args 0
  match k with
  | .object => if target ≠ r.objectConstructor then
      ordinaryCreateFromConstructor r target Realm.objectProto else direct r a
  | .function => functionConstructor r r.functionConstructor (some target) args opts
  | .boolean => boxed r target Realm.booleanProto (.boolean (a.toBoolean r.options.web))
  | .symbol => .raise .typeError

private theorem force_result (p : Program ObjectId) :
    Program.bind (objectResult p) requireObject = p := by
  unfold objectResult
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  exact Ecma262.Runtime.Program.bind_done _

theorem call_code (k : Kind) (r : Realm) (recv : Value) (args : List Value)
    (opts : ScriptSyntax.Options) :
    builtinCall r (k.ctor r) k.code recv args opts = onCall k r args opts := by
  cases k
  case object =>
    change ObjectFn.constructor r r.objectConstructor none (argument args 0) =
      objectResult (direct r (argument args 0))
    unfold ObjectFn.constructor direct
    split <;> rfl
  all_goals rfl

theorem new_code (k : Kind) (r : Realm) (args : List Value) (target : ObjectId)
    (opts : ScriptSyntax.Options) :
    builtinConstruct r (k.ctor r) k.code args target opts =
      some (onNew k r args target opts) := by
  cases k
  case object =>
    change some (Program.bind (ObjectFn.constructor r r.objectConstructor (some target)
      (argument args 0)) requireObject) = _
    simp only [ObjectFn.constructor,onNew,direct]
    split
    · exact congrArg some (force_result _)
    · split <;> exact congrArg some (force_result _)
  case boolean => exact congrArg some (force_result _)
  all_goals rfl

def boundary (k : Kind) (r : Realm) (p : Program α) : Program α :=
  withContext {realm := r,function := some (k.ctor r)} (exposeThrow r p)

private theorem dispatch {c : Cell} {m : Method α} {p : Program α}
    {δ : Dispatch} (found : h.objects o = some c)
    (implementation : δ.body h.contexts o c m = some p) :
    Runs δ h (invoke o m) final out ↔ Runs δ h p final out := by
  rw [Conventions.method_iff]
  constructor
  · rintro ⟨_,_,live,chosen,run⟩
    cases Option.some.inj (live.symm.trans found)
    cases Option.some.inj (chosen.symm.trans implementation)
    exact run
  · exact fun run => ⟨_,_,found,implementation,run⟩

theorem Installed.invokeCall (installed : Installed r h k) :
    let d := ecmaDispatch initial opts host policy
    Runs d h (invoke (k.ctor r) (.call recv args)) final out ↔
      Runs d h (boundary k r (onCall k r args opts)) final out := by
  intro d
  obtain ⟨cell,found,owner,flavor,_⟩ := installed.present
  apply dispatch found
  simp only [d,ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner,Option.map_some,call_code,boundary]

theorem Installed.construct (installed : Installed r h k) :
    let d := ecmaDispatch initial opts host policy
    Runs d h (Runtime.construct (k.ctor r) args target) final out ↔
      Runs d h (boundary k r (onNew k r args (target.getD (k.ctor r)) opts)) final out := by
  intro d
  obtain ⟨cell,found,owner,flavor,_,enabled,_⟩ := installed.present
  apply dispatch found
  simp only [d,ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner,enabled,ite_true,
    Option.bind_some,new_code,Option.map_some,boundary]

theorem Installed.prototype (installed : Installed r h k) :
    Runs (ecmaDispatch initial opts host policy) h (get (k.ctor r) (key "prototype"))
      h (.ok (.object (k.proto r))) := by
  obtain ⟨cell,found,owner,flavor,_,_,_,_,_,_,_,prop,_⟩ := installed.present
  refine .step (.invoke found (body := ordinaryGet (k.ctor r) (key "prototype") (.object (k.ctor r))) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody]
  · refine .step (.invoke found (body := .done (some (constant.data (.object (k.proto r)))))
      ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody,prop]

/-- All four objects can supply class heritage, including Symbol.
The constructor check and prototype read run on the installed heap. -/
theorem Installed.heritage (installed : Installed r h k) (caller : Realm) :
    Runs (ecmaDispatch initial opts host policy) h
      (ClassDefinition.superclassParents caller (.object (k.ctor r))) h
      (.ok ⟨some (k.proto r),k.ctor r⟩) := by
  obtain ⟨_,found,_,_,_,enabled,_⟩ := installed.present
  refine .step (.read found) ?_
  dsimp only [Program.bind]
  simp only [enabled,ite_true,Program.bind,Bind.bind,pure,Program.done]
  exact Runs.bind_normal installed.prototype .done

theorem Installed.target (installed : Installed r h k) (caller : Realm)
    (fallback : Realm → ObjectId) :
    Runs (ecmaDispatch initial opts host policy) h
      (getPrototypeFromConstructor caller (k.ctor r) fallback) h (.ok (k.proto r)) :=
  Runs.bind_normal installed.prototype .done

end Ecma262.Runtime.FundamentalConstructors
