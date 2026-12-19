module

public import Ecma262.Runtime.ViewConstructorsPublic

@[expose] public section

namespace Ecma262.Runtime.ViewConstructors.Shared

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open Sharing Memory Buffer DataBlocks
open WeakConstructors (enter)

variable {δ : Dispatch} {r : Realm} {h mid base final : Heap} {o p buf nt : ObjectId}
  {c backing : Cell} {b : BufferSlots} {v : DataViewSlots} {w : DataViewWitness}
  {order : Memory.Order} {n j start len : Nat} {limit : Option Nat}
variable {msg : Payload} {i : Nat} {xs bs : Bytes} {little : Bool} {t : Element}
variable {num : Numeric} {k : ViewElement}

def readEvent (msg : Payload) (j : Nat) (t : Element) (xs : Bytes) : MemoryEntry :=
  ⟨.read ⟨msg.data,j,t.size⟩ false false, xs⟩

def writeEvent (msg : Payload) (j : Nat) (t : Element) (xs : Bytes) : MemoryEntry :=
  ⟨.write ⟨msg.data,j,t.size⟩ .unordered false xs, []⟩

/-- This layer produces candidate memory events. A complete execution
must additionally discharge the memory model's read-from constraints. -/
theorem read (available : msg.Available h buf) (within : j + t.size ≤ msg.capacity)
    (width : xs.length = t.size) :
    Runs δ h (getValueFromBuffer buf j t false .unordered (some little))
      (emit h [readEvent msg j t xs]) (.ok (rawBytesToNumeric t xs little width)) := by
  unfold getValueFromBuffer
  apply Runs.bind_normal (Payload.read_slots available δ)
  rw [msg.shared.2.2.2]
  refine .step .resolve ?_
  simp only [Program.bind,getRawBytesFromSharedBlock,Bind.bind,Program.bind_assoc]
  change Runs _ _ (Program.bind
    (do if j + t.size > msg.capacity then return ← required none : Program Unit) _) _ _
  rw [ite_eq_right (Nat.not_lt.mpr within)]
  refine .step (.recordRead width) ?_
  change Runs _ _ (decodeElement t xs little) _ _
  rw [decodeElement,dite_eq_left width]
  exact .done

theorem write (available : msg.Available h buf) (within : j + t.size ≤ msg.capacity)
    (matchType : t.compatible num) :
    let xs := numericToRawBytes δ.host.agent.nan 0 t num little matchType
    Runs δ h (setValueInBuffer buf j t num false .unordered (some little))
      (emit h [writeEvent msg j t xs]) (.ok ()) := by
  intro xs
  unfold setValueInBuffer
  apply Runs.bind_normal (Payload.read_slots available δ)
  rw [msg.shared.2.2.2]
  refine .step .resolve ?_
  simp only [Program.bind]
  change Runs _ _ (Program.bind
    (do if j + t.size > msg.capacity then return ← required none : Program Unit) _) _ _
  rw [ite_eq_right (Nat.not_lt.mpr within)]
  refine .step .agent ?_
  have put : encodeElement δ.host.agent t num little =
      .done (numericToRawBytes δ.host.agent.nan 0 t num little matchType) := by
    cases num <;> simp only [Element.compatible] at matchType <;>
      simp only [encodeElement,matchType,dite_true] <;> rfl
  simp only [Program.bind,Bind.bind,Option.getD_some,put]
  exact .step (.recordWrite (raw_size _ _ _ _ _ _)) .done

def after (msg : Payload) (h : Heap) (order : Order) (bs : Bytes) :=
  match msg.lengthBlock with
  | none => h
  | some i => emit h [lengthRead i order bs]

def length (msg : Payload) (δ : Dispatch) (bs : Bytes) :=
  match msg.lengthBlock with
  | none => msg.capacity
  | some _ => Buffer.unpack (Buffer.endian δ.host.agent.littleEndian bs)

def observed (msg : Payload) (δ : Dispatch) (o : ObjectId) (v : DataViewSlots) (bs : Bytes) :
    DataViewWitness := ⟨o,v,some (length msg δ bs)⟩

theorem stays (available : msg.Available h buf) :
    msg.Available (after msg h order bs) buf := by
  unfold after
  split <;> exact available

def ValidLength (msg : Payload) (bs : Bytes) :=
  ∀ i, msg.lengthBlock = some i → bs.length = 8

theorem witness (live : h.objects o = some c) (slot : c.dataView = some v)
    (available : msg.Available h v.buffer) (width : ValidLength msg bs) :
    Runs δ h (makeDataViewWithBufferWitnessRecord o order) (after msg h order bs)
      (.ok (observed msg δ o v bs)) := by
  cases fixed : msg.lengthBlock with
  | some i =>
    apply (shared_witness live slot available fixed).mpr
    exact ⟨bs,width i fixed,by simp [after,fixed],by simp [observed,length,fixed]⟩
  | none =>
    obtain ⟨_,seen,data⟩ := available.2
    have mode := msg.shared.2.2.1
    rw [fixed] at mode
    have eq : cache msg.slots = some msg.capacity := by
      simp [cache,Payload.slots,fixed,BufferSlots.detached]
    have got := local_witness (δ := δ) (order := order) live slot seen data mode
    simp only [observed,after,length,fixed]
    rwa [eq] at got


theorem after_enter (r : Realm) (fn : ObjectId) :
    after msg (enter h r fn) order bs = enter (after msg h order bs) r fn := by
  unfold after
  split <;> rfl

theorem capacity {δ : Dispatch}
    (bounded : length msg δ bs ≤ msg.capacity)
    (ok : checkedViewIndex (observed msg δ o v bs) j k.type = .ok start) :
    start + k.type.size ≤ msg.capacity := by
  obtain ⟨n,len,_,_,fits⟩ := address (kind := k) ok
  exact Nat.le_trans fits ((Option.some.inj len) ▸ bounded)

theorem shared_get (pair : Pair r h mid o v c msg.slots) (holds : msg.Holds mid)
    (width : ValidLength msg bs) (bounded : length msg (ecmaDispatch r) bs ≤ msg.capacity)
    (small : j < 2^53) (ok : checkedViewIndex (observed msg (ecmaDispatch r) o v bs)
      j k.type = .ok start) (le : Bool) (readWidth : xs.length = k.type.size) :
    let last := emit (after msg mid .unordered bs) [readEvent msg start k.type xs]
    Success r mid last o (.get k) [number j,.boolean le]
      (typedValue (rawBytesToNumeric k.type xs (endianFlag k le) readWidth)) := by
  intro last
  obtain ⟨fn,_,lookup,entry⟩ := pair.installed.accessible
    (initial := r) (opts := {}) (host := {}) (policy := none)
    pair.frame pair.live (.get k) (n := 1) (by cases k <;> rfl)
  let inside := enter mid r fn
  have avail : msg.Available inside v.buffer := ⟨holds,c,pair.found,pair.slot⟩
  have back : last.contexts = mid.contexts := by
    unfold last after
    split <;> rfl
  have restore : {(enter last r fn) with contexts := mid.contexts} = last := by rw [← back]; rfl
  refine ⟨fn,lookup,?_⟩
  have run := invoke_ok (initial := r) (opts := {}) (host := {}) (policy := none)
    (final := enter last r fn) (recv := .object o) (args := [number j,.boolean le])
    (v := typedValue (rawBytesToNumeric k.type xs (endianFlag k le) readWidth)) entry
  rw [restore] at run
  apply run
  rw [get_method]
  refine get_after (h := inside) (v := v) (kind := k) pair.live rfl
    (BufferConstructors.numeric r small)
    (witness (h := inside) pair.live rfl avail width) ?_
  unfold observed at ok
  rw [little_flag _ _ _ _ le rfl,read_success (kind := k) ok]
  have observed := read (δ := ecmaDispatch r) (little := endianFlag k le)
    (stays (order := .unordered) (bs := bs) avail) (capacity (k := k) bounded ok) readWidth
  rw [show after msg inside .unordered bs = _ from after_enter r fn] at observed ⊢
  exact observed.bind_normal .done

theorem shared_set (pair : Pair r h mid o v c msg.slots) (holds : msg.Holds mid)
    (width : ValidLength msg bs) (bounded : length msg (ecmaDispatch r) bs ≤ msg.capacity)
    (small : j < 2^53) (ok : checkedViewIndex (observed msg (ecmaDispatch r) o v bs)
      j k.type = .ok start) (le : Bool) (matchType : k.type.compatible num) :
    let xs := numericToRawBytes (ecmaDispatch r).host.agent.nan 0 k.type num (endianFlag k le) matchType
    let last := emit (after msg mid .unordered bs) [writeEvent msg start k.type xs]
    Success r mid last o (.set k) [number j,typedValue num,.boolean le]
      .undefined := by
  intro xs last
  obtain ⟨fn,_,lookup,entry⟩ := pair.installed.accessible
    (initial := r) (opts := {}) (host := {}) (policy := none)
    pair.frame pair.live (.set k) (n := 2) (by cases k <;> rfl)
  let inside := enter mid r fn
  have avail : msg.Available inside v.buffer := ⟨holds,c,pair.found,pair.slot⟩
  have back : last.contexts = mid.contexts := by
    unfold last after
    split <;> rfl
  have restore : {(enter last r fn) with contexts := mid.contexts} = last := by rw [← back]; rfl
  refine ⟨fn,lookup,?_⟩
  have run := invoke_ok (initial := r) (opts := {}) (host := {}) (policy := none)
    (final := enter last r fn) (recv := .object o) (args := [number j,typedValue num,.boolean le])
    (v := .undefined) entry
  rw [restore] at run
  apply run
  rw [set_method]
  apply Runs.bind_normal (h' := enter last r fn) (a := ())
  · refine set_after (h := inside) (v := v) (kind := k) pair.live rfl
      (BufferConstructors.numeric r small) (compatible r matchType)
      (witness (h := inside) pair.live rfl avail width) ?_
    unfold observed at ok
    rw [little_flag _ _ _ _ le rfl,write_success (kind := k) ok]
    have store := write (δ := ecmaDispatch r) (little := endianFlag k le)
      (stays (order := .unordered) (bs := bs) avail) (capacity (k := k) bounded ok) matchType
    rw [show after msg inside .unordered bs = _ from after_enter r fn] at store ⊢
    exact store
  · exact .done

/-- The two getters each use a sequentially consistent observation.
A candidate execution may choose different length bytes for each call. -/
theorem properties (pair : Pair r h mid o v c msg.slots) (holds : msg.Holds mid)
    (width : ValidLength msg bs) :
    let d := ecmaDispatch r
    let w := observed msg d o v bs
    let last := after msg mid .sc bs
    Runs d mid (get o (key "buffer")) mid (.ok (.object v.buffer)) ∧
    Runs d mid (get o (key "byteOffset")) last (.ok (number w.byteOffset)) ∧
    Runs d mid (get o (key "byteLength")) last (.ok (number w.byteLength)) := by
  intro d w last
  have back : last.contexts = mid.contexts := by
    unfold last after
    split <;> rfl
  have restore (fn : ObjectId) : {(enter last r fn) with contexts := mid.contexts} = last := by
    rw [← back]
    rfl
  have see (fn : ObjectId) : Runs d (enter mid r fn) (makeDataViewWithBufferWitnessRecord o .sc)
      (enter last r fn) (.ok w) := by
    unfold last
    rw [← after_enter]
    exact witness (h := enter mid r fn) pair.live rfl ⟨holds,_,pair.found,pair.slot⟩ width
  refine ⟨pair.installed.getter pair.frame pair.live .buffer rfl (fun _ => .step (.read pair.live) .done),?_,?_⟩
  · obtain ⟨fn,_,desc,entry⟩ := pair.installed.member pair.frame .byteOffset
    apply pair.installed.inherited pair.live pair.frame.proto desc
    have run := invoke_ok (initial := r) (opts := {}) (host := {}) (policy := none)
      (final := enter last r fn) (recv := .object o) (args := []) (v := number w.byteOffset) entry
    rw [restore] at run
    apply run
    unfold dataViewMethod
    apply Runs.bind_normal (show Runs d (enter mid r fn) (requireObject (.object o)) (enter mid r fn) (.ok o) from .done)
    apply Runs.bind_normal (see fn)
    exact .done
  · obtain ⟨fn,_,desc,entry⟩ := pair.installed.member pair.frame .byteLength
    apply pair.installed.inherited pair.live pair.frame.proto desc
    have run := invoke_ok (initial := r) (opts := {}) (host := {}) (policy := none)
      (final := enter last r fn) (recv := .object o) (args := []) (v := number w.byteLength) entry
    rw [restore] at run
    apply run
    unfold dataViewMethod
    apply Runs.bind_normal (show Runs d (enter mid r fn) (requireObject (.object o)) (enter mid r fn) (.ok o) from .done)
    apply Runs.bind_normal (see fn)
    exact .done

end Ecma262.Runtime.ViewConstructors.Shared
