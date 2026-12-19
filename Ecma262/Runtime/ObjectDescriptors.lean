module

public import Ecma262.Runtime.ObjectDescriptors.Abrupt
public import Ecma262.Runtime.ObjectDescriptors.Public
public import Ecma262.Runtime.ObjectDescriptors.Output

@[expose] public section

namespace Ecma262.Runtime.ObjectDescriptors
open ReferenceRecords
open ArgumentAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o p : ObjectId}

open ObjectPublic (Installed Link publicCall)
open WeakConstructors (enter)
variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {b : Ordinary} {k : Key} {id : ObjectId} {pr : Property}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Omitting properties returns a new empty object with exactly the
requested prototype. In particular the null prototype is preserved. -/
theorem public_create (ins : Installed r h) (proto : Option ObjectId)
    (free : h.objects id = none) :
    Runs dispatch h (publicCall r (.ctor .create) recv [protoValue proto])
      (h.set id {base := Ordinary.create proto}) (.ok (.object id)) := by
  obtain ⟨fn,link⟩ := ins.methods (.ctor .create) rfl
  rw [ObjectPublic.observed ins link (create_without_descriptors proto)]
  exact ⟨_,.inl ⟨_,id,⟨id,free,rfl,rfl⟩,rfl,rfl⟩,rfl⟩

theorem public_descriptor (ins : Installed r h) (found : h.objects o = some {base := b})
    (prop : b.own k = some pr) (free : h.objects id = none) :
    Runs dispatch h (publicCall r (.ctor .getOwnPropertyDescriptor) recv [.object o,keyValue k])
      (resultHeap r h id (fullDescriptor pr)) (.ok (.object id)) := by
  obtain ⟨fn,link⟩ := ins.methods (.ctor .getOwnPropertyDescriptor) rfl
  rw [ObjectPublic.observed ins link (run_getOwnPropertyDescriptor _ _)]
  refine ⟨resultHeap r (enter h r fn) id (fullDescriptor pr),?_,?_⟩
  · rw [← run_getOwnPropertyDescriptor]
    apply (ordinary_descriptor (h := enter h r fn) found k).mpr
    rw [prop]
    exact ⟨id,free,rfl,rfl⟩
  · obtain ⟨(_|_),_,_⟩ := pr <;> rfl

theorem public_has (ins : Installed r h) (found : h.objects o = some {base := b}) :
    Runs dispatch h (publicCall r (.ctor .hasOwn) recv [.object o,keyValue k])
      h (.ok (.boolean (b.own k).isSome)) := by
  obtain ⟨fn,link⟩ := ins.methods (.ctor .hasOwn) rfl
  rw [ObjectPublic.observed ins link (run_hasOwn _ _)]
  refine ⟨enter h r fn,?_,rfl⟩
  rw [← run_hasOwn]
  exact (ordinary_has (h := enter h r fn) found k).mpr ⟨rfl,rfl⟩

end Ecma262.Runtime.ObjectDescriptors
