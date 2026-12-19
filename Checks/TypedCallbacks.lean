import Ecma262.Runtime.TypedCallbacks

namespace Checks.TypedCallbacks
open Ecma262 Ecma262.Runtime Ecma262.Runtime.TypedCallbacks
open TypedConstructors (Abstract Record Local)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {h : Heap} {o b t err : ObjectId} {access : SharedAccess}

def retired (h : Heap) (b : ObjectId) : Option (List Memory.Bytes) :=
  (h.objects b).bind fun c => c.buffer.map BufferSlots.retired

/-- The first call with value zero shrinks to zero. A second call, if
made, receives undefined even though the original fixed-length view is
now out of bounds. Each resize retires its predecessor's byte block. -/
theorem shrinking (ins : Abstract r h) (buffers : BufferConstructors.Record r h false access)
    (typed : h.objects o = some (Shrink.view r b)) (seen : h.objects b = some (Shrink.initial r)) :
    ∃ cb, let perform := fun name => TypedPublic.publicCall r name (.object o) [.object cb,.object b]
      let one := Shrink.first h r b
      let two := Shrink.second h r b
      Runs (ecmaDispatch r) h (perform (lit "every")) one (.ok (.boolean false)) ∧
      Runs (ecmaDispatch r) h (perform (lit "some")) two (.ok (.boolean false)) ∧
      Runs (ecmaDispatch r) h (perform (lit "forEach")) two (.ok .undefined) ∧
      retired one b = some [[0,0]] ∧ retired two b = some [[0,0],[]] := by
  obtain ⟨cb,_,go⟩ := Shrink.public_call ins buffers typed seen
  refine ⟨cb,go .every trivial,go .some trivial,go .forEach trivial,?_⟩
  simp only [retired,Shrink.first,Shrink.second,BufferConstructors.Resize.store,Heap.get_set]
  exact ⟨rfl,rfl⟩

/-- On the same input, map encounters the invalid species constructor
before the resize callback, filter after both callback effects. -/
theorem before_after (ins : Abstract r h) (buffers : BufferConstructors.Record r h false access)
    (free : h.objects err = none)
    (typed : h.objects o = some (Shrink.view r b)) (seen : h.objects b = some (Shrink.initial r)) :
    ∃ cb, let perform := fun name => TypedPublic.publicCall r name (.object o) [.object cb,.object b]
      let fail := fun z : Heap => z.set err (errorCell (r.errorProto (.native .typeError)))
      let thrown := Except.error (Abrupt.thrown (.object err))
      Runs (ecmaDispatch r) h (perform (lit "map")) (fail h) thrown ∧
      Runs (ecmaDispatch r) h (perform (lit "filter")) (fail (Shrink.second h r b)) thrown ∧
      retired (fail h) b = some [] ∧ retired (fail (Shrink.second h r b)) b = some [[0,0],[]] := by
  obtain ⟨cb,_,go⟩ := Shrink.public_fail ins buffers free typed seen
  have ne : b ≠ err := by rintro rfl; rw [seen] at free; contradiction
  refine ⟨cb,go false,go true,?_⟩
  simp only [retired,Shrink.second,BufferConstructors.Resize.store,Heap.get_other _ _ _ _ ne,
    Heap.get_set,seen]
  exact ⟨rfl,rfl⟩

/-- Both static calls perform inherited property lookup, actual allocation
and the Uint8 conversion. The allocated slot at byte zero contains 1. -/
theorem byte (ins : Abstract r h) (sub : Record r h .u8)
    (buffers : BufferConstructors.Record r h false access) (pass : unshadowed r h = true)
    (free : h.objects t = none) (space : h.objects b = none) (ne : t ≠ b)
    (found : h.objects o = some (Concrete.source r)) :
    let ctor := r.typedConstructor .u8
    let last := Concrete.after r h t b
    Runs (ecmaDispatch r) h (staticCall ctor .fromSource (.object ctor) [.object o]) last
      (.ok (.object t)) ∧
    Runs (ecmaDispatch r) h (staticCall ctor .ofItems (.object ctor) [.number (.ofInt 257)]) last
      (.ok (.object t)) ∧
    Runs (ecmaDispatch r) last (typedArrayGetElement t (.ofInt 0)) last
      (.ok (.number (.ofInt 1))) := by
  obtain ⟨act,write,post⟩ := Concrete.inherited ins sub buffers pass free space ne found
  refine ⟨act,write,?_⟩
  exact post.read (i := 0) (x := .ofInt 0) (raw := [1]) (by decide +kernel) (by decide) rfl rfl

end Checks.TypedCallbacks
