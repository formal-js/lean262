module

public import Ecma262.Runtime.ViewConstructorsDirect

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open WeakConstructors (Entry enter)

variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p buf nt : ObjectId}
  {c backing : Cell} {b : BufferSlots} {v : DataViewSlots} {w : DataViewWitness}
  {order : Memory.Order} {n j start len : Nat} {limit : Option Nat}
variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

/-- Only the prototype and the installed method cells are needed for
property lookup. Updating a separate backing buffer preserves these. -/
structure Intact (r : Realm) (h final : Heap) : Prop where
  proto : final.objects r.dataViewProto = h.objects r.dataViewProto
  function : ∀ i c, h.objects i = some c → c.callable = true → final.objects i = some c

theorem Intact.refl (r : Realm) (h : Heap) : Intact r h h := ⟨rfl,fun _ _ live _ => live⟩

theorem Intact.allocated (installed : Installed r h) (fresh : h.objects o = none)
    (v : DataViewSlots) : Intact r h (ready h o r.dataViewProto v) := by
  obtain ⟨_,seen,_⟩ := installed.ordinary
  have same := keeps h o r.dataViewProto v fresh
  exact ⟨same _ (by simp [seen]),fun i _ live _ => (same i (by simp [live])).trans live⟩

theorem Intact.replaced (frame : Intact r h mid) (installed : Installed r h)
    (found : mid.objects buf = some c) (backed : c.buffer = some b) (plain : c.callable = false)
    (next : Cell) : Intact r h (mid.set buf next) := by
  obtain ⟨_,seen,_,_,_,_,none,_⟩ := installed.ordinary
  constructor
  · have ne : r.dataViewProto ≠ buf := by
      rintro rfl
      cases Option.some.inj (found.symm.trans (frame.proto.trans seen))
      rw [none] at backed
      contradiction
    exact (Heap.get_other _ _ _ _ ne).trans frame.proto
  · intro i f atFn call
    have after := frame.function i f atFn call
    have ne : i ≠ buf := by
      rintro rfl
      cases Option.some.inj (found.symm.trans after)
      rw [plain] at call
      contradiction
    exact (Heap.get_other _ _ _ _ ne).trans after

theorem Installed.member (installed : Installed r h) (frame : Intact r h mid) (op : DataViewMethod) :
    ∃ fn label, StandardObjects.own h r.dataViewProto (.str op.name) =
      some (BufferConstructors.memberProperty (arity op) fn) ∧
      Entry r mid fn (.dataView op) label ((arity op).getD 0) false := by
  obtain ⟨fn,label,desc,_,entry⟩ := installed.methods op
  obtain ⟨cell,seen,_,_,callable,_⟩ := entry.live
  exact ⟨_,_,desc,entry.after ((frame.function fn cell seen callable).trans seen.symm)⟩

theorem Installed.accessible (installed : Installed r h) (frame : Intact r h mid)
    (live : mid.objects o = some (filled r.dataViewProto v)) (op : DataViewMethod) (method : arity op = some n) :
    let d := ecmaDispatch initial opts host policy
    ∃ fn label, Runs d mid (get o (.str op.name)) mid (.ok (.object fn)) ∧
      Entry r mid fn (.dataView op) label n false := by
  obtain ⟨fn,label,desc,entry⟩ := installed.member frame op
  rw [method] at desc entry
  exact ⟨_,_,installed.inherited live frame.proto desc .done,entry⟩

theorem Installed.getter (installed : Installed r h) (frame : Intact r h mid)
    (live : mid.objects o = some (filled r.dataViewProto v)) (op : DataViewMethod) (access : arity op = none)
    (read : ∀ fn, Runs (ecmaDispatch initial opts host policy) (enter mid r fn)
      (dataViewMethod r op (.object o) []) (enter mid r fn) (.ok value)) :
    Runs (ecmaDispatch initial opts host policy) mid (get o (.str op.name)) mid (.ok value) := by
  obtain ⟨fn,label,desc,entry⟩ := installed.member frame op
  rw [access] at desc
  exact installed.inherited live frame.proto desc
    (invoke_ok (final := enter mid r fn) entry (read fn))

def Properties (δ : Dispatch) (h : Heap) (o : ObjectId) (v : DataViewSlots)
    (cached : Option Nat) : Prop :=
  let w : DataViewWitness := ⟨o,v,cached⟩
  Runs δ h (get o (key "buffer")) h (.ok (.object v.buffer)) ∧
  Runs δ h (get o (key "byteLength")) h (.ok (number w.byteLength)) ∧
  Runs δ h (get o (key "byteOffset")) h (.ok (number w.byteOffset))

theorem Installed.properties (installed : Installed r h) (frame : Intact r h mid)
    (live : mid.objects o = some (filled r.dataViewProto v))
    (found : mid.objects v.buffer = some backing) (slot : backing.buffer = some b)
    (plain : b.growable = false) :
    Properties (ecmaDispatch initial opts host policy) mid o v (cache b) := by
  let d := ecmaDispatch initial opts host policy
  have observe (fn : ObjectId) : Runs d (enter mid r fn)
      (makeDataViewWithBufferWitnessRecord o .sc) (enter mid r fn) (.ok ⟨o,v,cache b⟩) :=
    local_witness (h := enter mid r fn) live rfl found slot plain
  refine ⟨installed.getter frame live .buffer rfl ?_,installed.getter frame live .byteLength rfl ?_,
    installed.getter frame live .byteOffset rfl ?_⟩
  · intro fn; exact .step (.read live) .done
  · intro fn
    unfold dataViewMethod
    apply Runs.bind_normal (show Runs d (enter mid r fn) (requireObject (.object o)) (enter mid r fn) (.ok o) from .done)
    apply Runs.bind_normal (observe fn)
    exact .done
  · intro fn
    unfold dataViewMethod
    apply Runs.bind_normal (show Runs d (enter mid r fn) (requireObject (.object o)) (enter mid r fn) (.ok o) from .done)
    apply Runs.bind_normal (observe fn)
    exact .done

theorem Properties.zero (properties : Properties δ h o v limit)
    (off : ¬ Fits ⟨o,v,limit⟩) :
    Runs δ h (get o (key "buffer")) h (.ok (.object v.buffer)) ∧
    Runs δ h (get o (key "byteLength")) h (.ok (.number .zero)) ∧
    Runs δ h (get o (key "byteOffset")) h (.ok (.number .zero)) := by
  obtain ⟨offResult,lenResult,_⟩ := invalid _ off 0 .u8
  unfold Properties at properties
  dsimp only at properties
  rw [offResult,lenResult] at properties
  exact properties

end Ecma262.Runtime.ViewConstructors
