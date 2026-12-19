module

public import Ecma262.Runtime.ViewConstructorsStages

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open Sharing
open WeakConstructors (enter wrap)
variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p buf nt : ObjectId}
  {c backing : Cell} {b : BufferSlots} {v : DataViewSlots} {w : DataViewWitness}
  {order : Memory.Order} {n j start len : Nat} {limit : Option Nat}
variable {requested : Value} {args : List Value}
  {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

theorem require (run : Runs δ h (requireObject arg) final (.ok buf)) :
    final = h ∧ arg = .object buf := by
  cases arg <;> cases run
  exact ⟨rfl,rfl⟩

/-- The two observations can differ. In particular the explicit
length is converted between them, and the NewTarget prototype getter
also runs between them. Freshness refers to the state after that getter. -/
def Created (δ : Dispatch) (r : Realm) (nt : ObjectId) (args : List Value)
    (h final : Heap) (o p : ObjectId) (v : DataViewSlots) : Prop :=
  ∃ initial afterOffset firstHeap afterSize base last before first after second,
    argument args 0 = .object v.buffer ∧ h.objects v.buffer = some initial ∧ initial.buffer.isSome = true ∧
    Runs δ h (interpret (toIndex r.options (argument args 1))) afterOffset (.ok v.byteOffset) ∧
    Runs δ afterOffset (bufferSlots v.buffer) afterOffset (.ok before) ∧ before.detached = false ∧
    Runs δ afterOffset (arrayBufferByteLength v.buffer .sc) firstHeap (.ok first) ∧ v.byteOffset ≤ first ∧
    Selected δ r (argument args 2) before.fixed v.byteOffset first firstHeap afterSize v.byteLength ∧
    Runs δ afterSize (getPrototypeFromConstructor r nt Realm.dataViewProto) base (.ok p) ∧
    base.objects o = none ∧
    Runs δ (base.set o (empty p)) (bufferSlots v.buffer) (base.set o (empty p)) (.ok after) ∧
    after.detached = false ∧
    Runs δ (base.set o (empty p)) (arrayBufferByteLength v.buffer .sc) last (.ok second) ∧
    v.byteOffset ≤ second ∧
    (argument args 2 ≠ .undefined → ∃ k, v.byteLength = some k ∧ v.byteOffset + k ≤ second) ∧
    final = last.set o (filled p v)

/-- Exact normal result. In particular no assumption about purity of
ToIndex or prototype access is needed. -/
theorem created_iff :
    Runs δ h (dataViewConstructor r (some nt) args) final (.ok o) ↔
      ∃ p v, Created δ r nt args h final o p v := by
  rw [factor]
  constructor
  · intro run0
    obtain ⟨_,buf,arg,run1⟩ := Allocation.split run0
    obtain ⟨rfl,eq⟩ := require arg
    obtain ⟨_,initial,read,run2⟩ := Allocation.split run1
    obtain ⟨_,live,rfl,same⟩ := EnvironmentRecords.issued read
    cases same
    split at run2
    case isFalse => cases run2
    rename_i branded
    obtain ⟨_,offset,index,run3⟩ := Allocation.split run2
    unfold afterOffset at run3
    obtain ⟨_,before,slotsRead,run4⟩ := Allocation.split run3
    obtain ⟨rfl,_⟩ := slots_frame slotsRead
    split at run4
    · cases run4
    rename_i attached
    obtain ⟨_,first,seen,run5⟩ := Allocation.split run4
    unfold afterFirst at run5
    split at run5
    · cases run5
    rename_i fits
    obtain ⟨_,size,choice,run6⟩ := Allocation.split run5
    obtain ⟨_,obj,constructed,run7⟩ := Allocation.split run6
    obtain ⟨base,p,getter,fresh,rfl⟩ := Instances.constructor_iff.mp constructed
    obtain ⟨after,last,second,again,valid,observed,fitsAgain,extra,finish,rfl⟩ :=
      (recheck_iff (show (base.set obj (empty p)).objects obj = some (empty p)
        from Heap.get_set ..)).mp run7
    exact ⟨p,⟨buf,offset,size⟩,_,_,_,_,_,_,_,_,_,_,eq,live,branded,index,slotsRead,
      Bool.eq_false_iff.mpr attached,seen,Nat.le_of_not_gt fits,select_iff.mp choice,getter,fresh,
      again,valid,observed,fitsAgain,extra,finish⟩
  · rintro ⟨p,v,initial,afterOffsetHeap,firstHeap,afterSize,base,last,before,first,after,
      second,src,live,branded,index,slotsRead,attached,seen,fits,choice,getter,fresh,
      again,valid,observed,fitsAgain,extra,finish⟩
    rw [src]
    apply Runs.bind_normal (show Runs δ h (requireObject (.object v.buffer)) h (.ok v.buffer) from .done)
    apply (CollectionKeys.Methods.read_at live).mpr
    rw [ite_eq_left branded]
    apply Runs.bind_normal index
    unfold afterOffset
    apply Runs.bind_normal slotsRead
    rw [attached,ite_eq_right (by decide)]
    apply Runs.bind_normal seen
    unfold afterFirst
    rw [ite_eq_right (Nat.not_lt.mpr fits)]
    apply Runs.bind_normal (select_iff.mpr choice)
    apply Runs.bind_normal (Instances.constructor_iff.mpr ⟨base,p,getter,fresh,rfl⟩)
    exact (recheck_iff (show (base.set o (empty p)).objects o = some (empty p) from
      Heap.get_set ..)).mpr ⟨_,_,_,again,valid,observed,fitsAgain,extra,finish,rfl⟩

theorem Installed.created (installed : Installed r h) {target : Option ObjectId} :
    let d := ecmaDispatch initial opts host policy
    Runs d h (construct r.dataViewConstructor args target) final (.ok o) ↔
      ∃ last p v, Created d r (target.getD r.dataViewConstructor) args
        (enter h r r.dataViewConstructor) last o p v ∧ final = {last with contexts := h.contexts} := by
  intro d
  rw [installed.construct_iff,wrap,GlobalAudit.restored]
  simp only [BufferConstructors.exposed_ok,created_iff,enter,d]
  constructor
  · rintro ⟨_,⟨_,_,proof⟩,rfl⟩; exact ⟨_,_,_,proof,rfl⟩
  · rintro ⟨_,_,_,proof,rfl⟩; exact ⟨_,⟨_,_,proof⟩,rfl⟩

theorem Installed.instance_shape (installed : Installed r h) {target : Option ObjectId}
    (run7 : Runs (ecmaDispatch initial opts host policy) h
      (construct r.dataViewConstructor args target) final (.ok o)) :
    ∃ p v, final.objects o = some (filled p v) ∧ Instances.FreshOrdinary (filled p v) p ∧
      (filled p v).hasInternalSlot .DataView = true ∧ argument args 0 = .object v.buffer ∧
      v.byteOffset < 2^53 ∧ final.contexts = h.contexts := by
  obtain ⟨last,p,v,proof,rfl⟩ := installed.created.mp run7
  obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_,_,index,_,_,_,_,_,_,_,_,_,_,_,_,finish⟩ := proof
  rw [finish]
  exact ⟨p,v,Heap.get_set ..,(fields p v).1,(fields p v).2.2.1,src,Grow.bounded index,rfl⟩

end Ecma262.Runtime.ViewConstructors
