import Ecma262.Runtime.ObjectDescriptors

namespace Ecma262.Runtime.ObjectDescriptors
open ReferenceRecords
open ArgumentAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o p : ObjectId}

namespace Tests
open TwoPhase
variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

private def fixture (h : Heap) (second : Value) : Heap :=
  ((h.set ⟨15⟩ original).set ⟨16⟩ (pair (.object ⟨17⟩) second)).set ⟨17⟩
    (ReflectAudit.lock (key "value") (.boolean false))

/-- Both failures are TypeErrors. Only one installs the new symbol. -/
theorem different_failures (h : Heap) (r : Realm) :
    let invalid := fixture h .null
    let conflict := fixture h (.object ⟨17⟩)
    let program := ObjectFn.defineProperties r (.object ⟨15⟩) (.object ⟨16⟩)
    Runs dispatch invalid program invalid (.error (.fault .typeError)) ∧
    Runs dispatch conflict program (conflict.set ⟨15⟩ changed) (.error (.fault .typeError)) ∧
    (invalid.objects ⟨15⟩).bind (fun c => c.base.own a) = none ∧
    ((conflict.set ⟨15⟩ changed).objects ⟨15⟩).bind (fun c => c.base.own a) =
      some ⟨.data (.boolean false) false,false,false⟩ := by
  intro invalid conflict program
  refine ⟨conversion_failure (attrs := ⟨17⟩) (x := .boolean false) _ ?_ ?_,
    definition_failure (attrs := ⟨17⟩) ?_ ?_ ?_,?_,?_⟩
  · simp [invalid,fixture,Heap.set]
  · exact Heap.get_set _ _ _
  · simp [conflict,fixture,Heap.set]
  · simp [conflict,fixture,Heap.set]
  · exact Heap.get_set _ _ _
  · simp [invalid,fixture,Heap.set,changed_keys.1]
  · simp [Heap.get_set,changed_keys.2.1]

/-- A non-object target is rejected before an object key is coerced,
and null is rejected before the same key can be used by either query. -/
theorem precedence (keyArg attrs : ObjectId) :
    run δ (ObjectFn.defineProperty r (.boolean true) (.object keyArg) (.object attrs)) =
      failure .typeError ∧
    run δ (ObjectFn.hasOwn r .null (.object keyArg)) = failure .typeError ∧
    run δ (ObjectFn.getOwnPropertyDescriptor r .null (.object keyArg)) = failure .typeError ∧
    run δ (ObjectFn.create r .undefined (.object attrs)) = failure .typeError := by
  simp only [run_defineProperty,run_hasOwn,run_getOwnPropertyDescriptor,run_create,
    single,has,query,create,ArgumentAudit.expectObject,ReflectAudit.asPrototype,
    objectFor,followed_failure,and_self]

theorem declared_get_undefined : entries ⟨.accessor (some none) none,none,some false⟩ =
    [(key "get",.undefined),(key "configurable",.boolean false)] := rfl

theorem null_prototype (ins : ObjectPublic.Installed r h) (free : h.objects o = none) :
    Runs dispatch h (ObjectPublic.publicCall r (.ctor .create) .undefined [.null])
      (h.set o {base := Ordinary.create none}) (.ok (.object o)) :=
  public_create ins none free

private def accessor (fn : ObjectId) : Property := ⟨.accessor (some fn) none,false,true⟩

/-- Even a missing heap entry for the getter cannot make the query invoke
the getter. The symbol is own and non-enumerable. -/
theorem symbol_descriptor (fn id : ObjectId) (ins : ObjectPublic.Installed r h)
    (src : h.objects o = some {base := (Ordinary.create none).put a (accessor fn)})
    (free : h.objects id = none) :
    Runs dispatch h
      (ObjectPublic.publicCall r (.ctor .getOwnPropertyDescriptor) .null [.object o,keyValue a])
      (resultHeap r h id (fullDescriptor (accessor fn))) (.ok (.object id)) ∧
    entries (fullDescriptor (accessor fn)) =
      [(key "get",.object fn),(key "set",.undefined),(key "enumerable",.boolean false),
        (key "configurable",.boolean true)] :=
  ⟨public_descriptor ins src (by simp [Ordinary.put]) free,rfl⟩
end Tests

end Ecma262.Runtime.ObjectDescriptors
