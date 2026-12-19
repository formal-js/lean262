import Ecma262.Runtime.ViewValues

namespace Ecma262.Runtime.ViewValues.Checks
open StandardObjects Memory ReferenceRecords
open ViewConstructors (Installed filled)
open WeakConstructors (Entry)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {o buf fn err : ObjectId} {mode : SharedAccess}
    {c : Cell} {v : DataViewSlots}

def backing : BufferSlots :=
  {data := some (.localBytes [1,2,3,4]),byteLength := 4,maxByteLength := some 8}

def changedBuffer (r : Realm) (fn : ObjectId) : Cell :=
  {base := ((Ordinary.create (some r.arrayBufferProto)).put (.sym r.options.toPrimitiveSymbol)
      ⟨.data .undefined true,true,true⟩).put valueOfKey ⟨.data (.object fn) true,true,true⟩,
   buffer := some backing}

theorem configure (entry : Entry r h fn (.arrayBuffer .resize) (lit "resize") 1 false)
    (live : h.objects buf = some (changedBuffer r fn)) :
    Reentrant r h buf fn (changedBuffer r fn) backing [1,2,3,4] 8 := by
  refine ⟨live,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,entry⟩ <;>
    simp [changedBuffer,Ordinary.put,valueOfKey]

/-- Actual ArrayBuffer and DataView built-ins. For example, the caller
of `view.getUint8(buf)` observes a TypeError on a fixed nonempty view,
whereas the caller of `view.setFloat32(0, buf)` observes a RangeError
on a tracking view starting at zero. A BigInt setter converts undefined
before checking that same zero-length view and throws a TypeError. -/
theorem nested (arrays : BufferConstructors.Record r h false mode) (views : Installed r h) :
    ∃ fn, own h r.arrayBufferProto (key "resize") =
        some (Attributes.data {} (.object fn)) ∧
      ∀ buf o err, h.objects buf = some (changedBuffer r fn) → o ≠ buf → h.objects err = none →
      let z := BufferConstructors.Resize.store h buf (changedBuffer r fn) backing [1,2,3,4] 0
      let fail := fun reason => z.set err (errorCell (r.errorProto (.native reason)))
      let thrown := Except.error (ε := Abrupt) (α := Value) (.thrown (.object err))
      (h.objects o = some (filled r.dataViewProto ⟨buf,1,some 2⟩) →
        Runs (ecmaDispatch r) h (access o (.get .u8) (.object o) [.object buf])
          (fail .typeError) thrown) ∧
      (h.objects o = some (filled r.dataViewProto ⟨buf,0,none⟩) →
        Runs (ecmaDispatch r) h (access o (.set .f32) (.object o) [.undefined,.object buf])
          (fail .rangeError) thrown ∧
        Runs (ecmaDispatch r) h (access o (.set .u64) (.object o) [.undefined,.object buf])
          (fail .typeError) thrown) := by
  obtain ⟨fn,label,desc,name,entry⟩ :=
    arrays.methods (lit "resize",some 1,.resize) (by decide)
  have eq : label = lit "resize" := Subtype.ext name
  subst label
  refine ⟨fn,desc,?_⟩
  intro buf o err live ne fresh z fail thrown
  have setup := configure (r := r) (fn := fn) entry live
  exact ⟨fun fixed => setup.public views (.refl r h) fixed ne fresh false .u8,
    fun track => ⟨setup.public views (.refl r h) track ne fresh true .f32,
      setup.public views (.refl r h) track ne fresh true .u64⟩⟩

def shared : Sharing.Payload := ⟨42,128,some 41,by decide⟩
def two : Bytes := [2,0,0,0,0,0,0,0]

/-- A failing shared store emits exactly the unordered length read.
It never writes a byte. The event list is at the candidate execution
layer, before validating memory-model constraints. -/
theorem too_short (live : h.objects o = some c) (slot : c.dataView = some ⟨buf,0,none⟩)
    (backed : shared.Available h buf) :
    Runs (ecmaDispatch r) h (dataViewMethod r (.set .u32) (.object o) [.undefined,.number .one])
      (DataBlocks.emit h [⟨.read ⟨41,0,8⟩ false false,two⟩]) (.error (.fault .rangeError)) := by
  apply (scalar_iff (wr := true) (k := .u32) live slot).mpr
  refine .inr ⟨h,0,⟨rfl,rfl⟩,.inr ⟨h,some (.number .one),?_,?_⟩⟩
  · exact .inl ⟨_,_,.inl ⟨h,.one,⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
  · exact grow_fault live slot backed (id := 41) rfl (bs := two) rfl rfl

/-- No witness read on an invalid index, even with an incompatible
BigInt value and invalid backing. -/
theorem index_first (δ : Dispatch) (live : h.objects o = some c) (slot : c.dataView = some v) :
    Runs δ h (dataViewMethod r (.set .f64) (.object o) [.number (.inf false),.bigint 1])
      h (.error (.fault .rangeError)) :=
  index_error (wr := true) (k := .f64) live slot ⟨rfl,rfl⟩

end Ecma262.Runtime.ViewValues.Checks
