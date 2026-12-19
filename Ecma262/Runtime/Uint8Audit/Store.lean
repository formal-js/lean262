module

public import Ecma262.Runtime.Uint8Audit.Write
public import Ecma262.Runtime.TypedConstructorsAllocation

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Memory Uint8
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {δ : Dispatch} {r initial : Realm} {h mid final : Heap} {o err id : ObjectId}
  {c backing : Cell} {view : TypedArraySlots} {b : BufferSlots} {old : Bytes}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {result : DecodeResult} {access : SharedAccess}

local notation "dispatch" => ecmaDispatch initial opts host policy

def syntaxCell (r : Realm) := errorCell (r.errorProto (.native .syntaxError))

theorem reject (bad : result.syntaxError = true) (fresh : h.objects err = none) :
    Runs δ h (allocateResult r result) (h.set err (syntaxCell r))
      (.error (.thrown (.object err))) := by
  rw [allocateResult,ite_eq_left bad]
  exact .step (.alloc fresh) .done

/-- Static decoders allocate via the method's intrinsic constructor.
The result occupies its entire new backing block. -/
theorem allocate (typed : TypedConstructors.Record r h .u8)
    (normal : BufferConstructors.Record r h false access) (good : result.syntaxError = false)
    (run : Runs dispatch h (allocateTypedArray r .u8 (r.typedConstructor .u8) result.bytes.length)
      mid (.ok o)) :
    ∃ final c view backing b, Runs dispatch h (allocateResult r result) final (.ok (.object o)) ∧
      final.objects o = some c ∧ c.typedArray = some view ∧ view.element = .u8 ∧
      view.byteOffset = 0 ∧ view.arrayLength = some result.bytes.length ∧
      final.objects view.buffer = some backing ∧ backing.buffer = some b ∧
      b.byteLength = result.bytes.length ∧ b.data = some (.localBytes result.bytes) := by
  obtain ⟨c,v,base,b,cell,tag,found,slot,ne,u8,zero,len,size⟩ := typed.allocated normal run
  let updated := update base b result.bytes
  refine ⟨mid.set v.buffer updated,c,v,updated,{b with data := some (.localBytes result.bytes)},
    ?_,(Heap.get_other _ _ _ _ ne).trans cell,tag,u8,zero,len,Heap.get_set ..,rfl,?_,rfl⟩
  · simp only [allocateResult,good,Bool.false_eq_true,↓reduceIte]
    apply Runs.bind_normal run
    apply Runs.bind_normal (typedSlots cell tag)
    apply Runs.bind_normal (ViewConstructors.hasSlots found slot)
    exact .step (.read found) (.step (.write found) .done)
  · exact size.trans (Nat.one_mul _)

theorem throw_after (bad : result.syntaxError = true) (fresh : h.objects err = none)
    (writes : Runs δ (h.set err (syntaxCell r))
      (setUint8ArrayBytes o result.bytes) final (.ok ())) :
    Runs δ h (storeResult r o result) final (.error (.thrown (.object err))) := by
  rw [storeResult,ite_eq_left bad]
  apply Runs.bind_normal (show Runs δ h (thrownValue r (.fault .syntaxError)) (h.set err (syntaxCell r))
    (.ok (Value.object err)) from .step (.alloc fresh) .done)
  apply Runs.bind_normal (show Runs δ (h.set err (syntaxCell r)) (pure (some (Value.object err)))
    (h.set err (syntaxCell r)) (.ok (some (Value.object err))) from .done)
  exact Runs.bind_normal writes .done

/-- The syntax exception is allocated before copying. Every successfully
decoded byte is committed even though the result is abrupt. -/
theorem partial_write (bad : result.syntaxError = true) (fresh : h.objects err = none)
    (object : h.objects o = some c) (typed : c.typedArray = some view)
    (found : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (data : b.data = some (.localBytes old))
    (fits : view.byteOffset + result.bytes.length ≤ old.length) :
    ∃ final, Runs δ h (storeResult r o result) final (.error (.thrown (.object err))) ∧
      final.objects err = some (syntaxCell r) ∧
      final.objects view.buffer = some (update backing b (replaceBytes old view.byteOffset result.bytes)) ∧
      ∀ j, j ≠ view.buffer → j ≠ err → final.objects j = h.objects j := by
  have ne : o ≠ err := by intro e; subst o; simp [fresh] at object
  have nb : view.buffer ≠ err := by intro e; simp [e,fresh] at found
  let start := h.set err (syntaxCell r)
  have obj : start.objects o = some c := (Heap.get_other _ _ _ _ ne).trans object
  have buf : start.objects view.buffer = some backing := (Heap.get_other _ _ _ _ nb).trans found
  obtain ⟨final,run,eff,frame⟩ := stored (δ := δ) obj typed buf slot data fits
  exact ⟨final,throw_after bad fresh run,(frame err nb.symm).trans (Heap.get_set ..),eff,
    fun j x y => (frame j x).trans (Heap.get_other _ _ _ _ y)⟩

def count (n : Nat) : Property := ⟨.data (.number (.ofInt n)) true,true,true⟩
def empty (r : Realm) := ordinaryWithSlots (some r.objectProto) []
def first (r : Realm) (res : DecodeResult) : Cell :=
  {empty r with base := (empty r).base.put (key "read") (count res.read)}
def counts (r : Realm) (res : DecodeResult) : Cell :=
  {first r res with base := (first r res).base.put (key "written") (count res.bytes.length)}

theorem fields (r : Realm) (res : DecodeResult) :
    (counts r res).base.own (key "read") = some (count res.read) ∧
    (counts r res).base.own (key "written") = some (count res.bytes.length) ∧
    (counts r res).base.prototype = some r.objectProto := by
  exact ⟨rfl,rfl,rfl⟩

def returned (h : Heap) (id : ObjectId) (r : Realm) (res : DecodeResult) :=
  ((h.set id (empty r)).set id (first r res)).set id (counts r res)

theorem finish (good : result.syntaxError = false)
    (writes : Runs dispatch h (setUint8ArrayBytes o result.bytes) mid (.ok ()))
    (fresh : mid.objects id = none) :
    Runs dispatch h (storeResult r o result) (returned mid id r result) (.ok (.object id)) := by
  have read : Runs dispatch (mid.set id (empty r))
      (createDataPropertyOrThrow id (key "read") (.number (.ofInt result.read)))
      ((mid.set id (empty r)).set id (first r result)) (.ok ()) :=
    .step (.invoke (Heap.get_set ..) (body := saveChange id (empty r) (true,(first r result).base))
      rfl (.step (.write (Heap.get_set ..)) .done)) .done
  have written : Runs dispatch ((mid.set id (empty r)).set id (first r result))
      (createDataPropertyOrThrow id (key "written") (.number (.ofInt result.bytes.length)))
      (returned mid id r result) (.ok ()) :=
    .step (.invoke (Heap.get_set ..) (body := saveChange id (first r result) (true,(counts r result).base))
      rfl (.step (.write (Heap.get_set ..)) .done)) .done
  simp only [storeResult,good,Bool.false_eq_true,↓reduceIte]
  apply Runs.bind_normal (show Runs dispatch h (pure (none : Option Value)) h (.ok none) from .done)
  apply Runs.bind_normal writes
  apply Runs.bind_normal (show Runs dispatch mid (ordinaryObjectCreate (some r.objectProto))
    (mid.set id (empty r)) (.ok id) from .step (.alloc fresh) .done)
  exact Runs.bind_normal read (Runs.bind_normal written .done)

end Ecma262.Runtime.Uint8Audit
