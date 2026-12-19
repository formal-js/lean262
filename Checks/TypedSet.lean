import Ecma262.Runtime.TypedSet.Conversion

namespace Checks.TypedSet
open Ecma262 Ecma262.Runtime Ecma262.Runtime.TypedSet
open Memory
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r initial : Realm} {h : Heap} {dst src buf tmp fn : ObjectId}
    {dc sc backing : Cell} {b : BufferSlots}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- In a little-endian Float32 view these first eight bytes encode a
noncanonical NaN payload and negative zero. The second float's source
window overlaps the first float's destination. -/
def first : Bytes := [1,0,192,127]
def second : Bytes := [0,0,0,128]
def previous : Bytes := [0,0,0,128,1,2,3,4]

theorem shifted_float32 {access : SharedAccess}
    (ins : TypedConstructors.Abstract r h)
    (link : TypedPublic.Link r h (lit "set") 1 (.typedMethod .set) fn)
    (arrayCtor : BufferConstructors.Record r h false access)
    (target : h.objects dst = some dc)
    (toView : dc.typedArray = some (fixedTypedArray buf (.float .binary32) 4 2))
    (source : h.objects src = some sc)
    (fromView : sc.typedArray = some (fixedTypedArray buf (.float .binary32) 0 2))
    (buffer : h.objects buf = some backing) (slot : backing.buffer = some b)
    (bytes : b.data = some (.localBytes (first ++ previous))) (size : b.byteLength = 12)
    (fresh : h.objects tmp = none)
    (limits : BufferConstructors.Limits dispatch (WeakConstructors.enter h r fn)
      tmp r.arrayBufferProto 8 none) :
    ∃ final, Runs dispatch h (TypedPublic.publicCall r (lit "set") (.object dst) [.object src])
      final (.ok .undefined) ∧
      final.objects buf = some (Uint8Audit.update backing b (first ++ first ++ second)) ∧
      final.memoryEvents = h.memoryEvents := by
  obtain ⟨f,ok,written,_,same,_⟩ := public_local (before := first) (old := previous)
    (rest := []) ins link arrayCtor target toView source fromView buffer slot bytes size rfl
    (by rw [size]; decide) fresh limits
  exact ⟨f,ok,written,same⟩

theorem prior_write_survives {sym : SymbolId} {err : ObjectId}
    (installed : TypedConstructors.Abstract r h)
    (link : TypedPublic.Link r h (lit "set") 1 (.typedMethod .set) fn)
    (target : h.objects dst = some dc) (toView : dc.typedArray = some (fixedTypedArray buf .u8 0 2))
    (source : h.objects src = some (throwingSource 127 sym))
    (buffer : h.objects buf = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes [0,33])) (size : b.byteLength = 2)
    (diff : dst ≠ buf) (apart : src ≠ buf) (fresh : h.objects err = none) :
    ∃ final, Runs dispatch h (TypedPublic.publicCall r (lit "set") (.object dst) [.object src])
      final (.error (.thrown (.object err))) ∧
      final.objects buf = some (Uint8Audit.update backing b [127,33]) :=
  ⟨_,partial_public installed link target toView source buffer slot data size diff apart fresh⟩

private def twoSlots : BufferSlots := {data := some (.localBytes [11,22]),byteLength := 2}
private def two : Cell := {base := Ordinary.create none,buffer := some twoSlots}
private def view (o : ObjectId) (e : Buffer.Element) (n : Nat) : Cell :=
  {base := Ordinary.create none,typedArray := some (fixedTypedArray o e 0 n)}

def installed (h : Heap) : Heap :=
  ((h.set ⟨0⟩ two).set ⟨1⟩ (view ⟨0⟩ .u8 2)).set ⟨2⟩ (view ⟨0⟩ .i64 0)

private theorem target (δ : Dispatch) (h : Heap) :
    TypedIndex.bounds δ ⟨1⟩ (installed h) (installed h)
      (.ok ⟨⟨1⟩,fixedTypedArray ⟨0⟩ .u8 0 2,some 2⟩) :=
  fixed_bounds (dc := view ⟨0⟩ .u8 2) (backing := two) (b := twoSlots) rfl rfl rfl rfl rfl rfl (by decide)

private theorem source (δ : Dispatch) (h : Heap) :
    TypedIndex.bounds δ ⟨2⟩ (installed h) (installed h)
      (.ok ⟨⟨2⟩,fixedTypedArray ⟨0⟩ .i64 0 0,some 2⟩) :=
  fixed_bounds (dc := view ⟨0⟩ .i64 0) (backing := two) (b := twoSlots) rfl rfl rfl rfl rfl rfl (by decide)

theorem empty_mismatch (δ : Dispatch) (r : Realm) (h : Heap) :
    Runs δ (installed h) (TypedFn.setFromTypedArray r ⟨1⟩ (some 2) ⟨2⟩) (installed h)
      (.error (.fault .typeError)) :=
  content_before_copy (target δ h) (source δ h) (by decide) (by decide)

theorem too_far_first (δ : Dispatch) (r : Realm) (h : Heap) :
    Runs δ (installed h) (TypedFn.setFromTypedArray r ⟨1⟩ (some 3) ⟨2⟩) (installed h)
      (.error (.fault .rangeError)) :=
  extent_before_content (target δ h) (source δ h) (.inr ⟨3,rfl,by decide⟩)

theorem positive_infinity_null (δ : Dispatch) (r : Realm) (h : Heap) :
    Runs δ (installed h) (typedMethod r .set (.object ⟨1⟩) [.null,.number (.inf false)])
      (installed h) (.error (.fault .typeError)) := by
  change ReferenceRecords.run _ (TypedFn.set r (.object ⟨1⟩) .null (.number (.inf false))) _ _ _
  rw [run_set]
  exact .inl ⟨installed h,fixedTypedArray ⟨0⟩ .u8 0 2,
    (TypedIndex.slots_at (c := view ⟨0⟩ .u8 2) rfl rfl).mpr ⟨rfl,rfl⟩,
    .inl ⟨installed h,.inf false,⟨rfl,rfl⟩,.inl ⟨installed h,none,⟨rfl,rfl⟩,
      .inr ⟨_,.inl ⟨_,_,target δ h,.inr ⟨_,⟨rfl,rfl⟩,rfl⟩⟩,rfl⟩⟩⟩⟩

theorem negative_infinity_null (δ : Dispatch) (r : Realm) (h : Heap) :
    Runs δ (installed h) (typedMethod r .set (.object ⟨1⟩) [.null,.number (.inf true)])
      (installed h) (.error (.fault .rangeError)) := by
  change ReferenceRecords.run _ (TypedFn.set r (.object ⟨1⟩) .null (.number (.inf true))) _ _ _
  rw [run_set]
  exact negative (c := view ⟨0⟩ .u8 2) (view := fixedTypedArray ⟨0⟩ .u8 0 2)
    (n := .inf true) rfl rfl ⟨rfl,rfl⟩ (.inl rfl)

theorem actual_shared_alias :
    alias ⟨1⟩ ⟨2⟩ {data := some (.shared 7 32)} {data := some (.shared 7 32)} = true ∧
    alias ⟨1⟩ ⟨2⟩ {data := some (.localBytes [1])} {data := some (.localBytes [1])} = false :=
  ⟨rfl,rfl⟩

theorem widened (r : Realm) {s d : BufferSlots} (little : δ.host.agent.littleEndian = true)
    (source : h.objects src = some sc) (sSlot : sc.buffer = some s)
    (sData : s.data = some (.shared 0 4))
    (target : h.objects dst = some dc) (dSlot : dc.buffer = some d)
    (dData : d.data = some (.shared 1 8)) :
    move δ src dst 0 0 .u8 .u16 1 h
      (DataBlocks.emit h [⟨.read ⟨0,1,1⟩ false true,[255]⟩,
        ⟨.write ⟨1,2,2⟩ .unordered true [255,0],[]⟩]) (.ok ()) := by
  have proof := (converted_pair (δ := δ) (t := .u8) (u := .u16)
    (a := 0) (b := 0) (i := 1) (bytes := [255])
    source sSlot sData target dSlot dData (by decide) (by decide) rfl rfl r.options).1
  have eq : outputBytes δ .u8 .u16 rfl [255] rfl = [255,0] := by
    simp only [outputBytes,convertedValue,little]
    let byte : Uint8.Octet := 255
    change Buffer.endian true (Buffer.pack
      (BitVec.ofInt (8*Buffer.Element.u16.size) (Number.ofInt byte.val).intForBits).toNat
        Buffer.Element.u16.size) = _
    rw [Uint8Audit.bits]
    simp [Buffer.endian,Buffer.pack,Buffer.Element.size,byte]
    decide
  rw [eq] at proof
  exact proof

end Checks.TypedSet
