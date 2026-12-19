module

public import Ecma262.Runtime.WaitDelivery.Read
public import Ecma262.Runtime.BufferConstructors.Local
public import Ecma262.Runtime.PromiseAudit.Frame

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WaitDelivery
open Memory RealmStages RealmLayout PromiseAudit PromiseAudit.States

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 2400000

/-- The host queues and cluster are unchanged by method installation. -/
def idle (s : State) := Quiet s.heap ∧ s.heap.waiters = ({} : Waiters.State) ∧
  s.heap.sharedBlocks 0 = none ∧ s.heap.memoryEvents = []

private theorem preserved {r : Realm} {s t : State} (ok : checkAll r s steps = some t) :
    idle s → idle t := by
  have one {u v : State} {step : Step} (pass : check r u step = some v) : idle u → idle v := by
    have written {x y : State} {o k data w cfg} (p : x.write o k data w cfg = some y) :
        idle x → idle y := by
      unfold State.write at p
      split at p <;> try contradiction
      split at p <;> cases p
      exact id
    cases step with
    | allocate entry =>
      simp only [check] at pass
      split at pass <;> cases pass
      cases entry <;> exact id
    | put => exact written pass
    | method =>
      simp only [check] at pass
      have ok := written pass; exact ok
    | accessor o k name g set =>
      have before {x y : State} {op n pre raw} (p : x.prefixed r op n pre raw = some y) :
          idle x → idle y := by
        simp only [State.prefixed] at p
        split at p <;> cases p
        exact id
      have after {x y : State} {o k g setter} (p : x.setAccessor o k g setter = some y) :
          idle x → idle y := by
        unfold State.setAccessor at p
        split at p <;> try contradiction
        split at p <;> cases p
        exact id
      simp only [check,State.accessor,Option.bind_eq_bind,Option.bind_eq_some_iff] at pass
      obtain ⟨a,first,last⟩ := pass
      cases set with
      | none => exact fun q => after last (before first q)
      | some code =>
        simp only [Option.bind_eq_some_iff] at last
        obtain ⟨_,next,done⟩ := last
        exact fun q => after done (before next (before first q))
  induction steps generalizing s with
  | nil => cases ok; exact id
  | cons first rest ih =>
    rw [checkAll,Option.bind_eq_some_iff] at ok
    obtain ⟨_,step,more⟩ := ok
    exact fun q => ih more (one step q)

def slots : BufferSlots := {data := some (.shared 0 4),byteLength := 4}
def cell (r : Realm) := BufferConstructors.filled r.sharedArrayBufferProto slots

/-- A single four-byte block, initialized by the real CreateSharedByteDataBlock. -/
def buffer (r : Realm) (s : State) :=
  (DataBlocks.initialized s.heap 0 4).set ⟨s.next⟩ (cell r)

def setup (r : Realm) : Program ObjectId := do
  let shared ← createSharedByteDataBlock 4
  alloc (BufferConstructors.filled r.sharedArrayBufferProto {data := some shared,byteLength := 4})

def destination (r : Realm) (s : State) := finish r (buffer r s) (s.next+1) 0

def allocated (r : Realm) (s : State) :=
  (destination r s).set ⟨s.next+5⟩ (ProxyAudit.empty r)

def zeroRead (r : Realm) (s : State) := sampled (destination r s) 0 0 .i32 [0,0,0,0]

def start (r : Realm) (s : State) :=
  registration r (zeroRead r s) ⟨0,0⟩ (capAt (s.next+1)) ⟨1⟩ ⟨s.next+5⟩

def wait (r : Realm) (s : State) :=
  enterRead r ⟨0,0⟩ ⟨s.next⟩ .i32 (capAt (s.next+1)) ⟨s.next+5⟩ (.number .zero)

def Stages (r : Realm) (s : State) :=
  Runs (stageDispatch r) empty (installPromise r) s.heap (.ok ()) ∧
  Runs (ecmaDispatch r) s.heap (setup r) (buffer r s) (.ok ⟨s.next⟩) ∧
  Runs (ecmaDispatch r) (buffer r s) (AtomicWait.newDestination r .«async»)
    (allocated r s) (.ok (.promise (capAt (s.next+1)) ⟨s.next+5⟩)) ∧
  Runs ((env r).dispatch r.agentSignifier) (allocated r s)
    (wait r s) (start r s).ownerHeap (.ok (.object ⟨s.next+5⟩)) ∧
  (start r s).ownerHeap.objects ⟨s.next+5⟩ =
    some (AtomicsAudit.pair r true (.object (start r s).cap.promise)) ∧
  (start r s).index = 5

theorem zero (little : Bool) :
    typedValue (Buffer.rawBytesToNumeric .i32 [0,0,0,0] little rfl) = .number .zero := by
  cases little <;> decide +kernel

/-- Construct the initial capability via the installed Promise constructor.
The setup is a shared block with a fresh cell, without the public SAB or
typed-array constructors. The DoWait suffix runs the exact shared read
and registers the waiter. Allocation uses the default allocation policy,
registration uses the owner-local UTC clock of the scheduling environment. -/
theorem construct (p : Policies) (base : Nat) :
    let r := realm p base
    ∃ s, Stages r s ∧ (start r s).Valid := by
  intro r
  have clear : Clear ⟨empty,base+129⟩ := fun _ _ => rfl
  obtain ⟨s,pass,_,install,live⟩ := install_layout p base (Nat.le_refl _) rfl rfl clear
  have fresh := checkAll_clear _ _ _ _ clear pass
  have addr := fresh ⟨s.next⟩ (Nat.le_refl _)
  have free : vacant (buffer r s) 0 := by
    intro id _
    change s.heap.promiseRecords id = none
    rw [frame pass]; rfl
  obtain ⟨q,blank,unused,log⟩ := preserved pass ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  have space : Clear ⟨buffer r s,s.next+1⟩ := by
    intro j high
    change s.next + 1 ≤ j.id at high
    have ne : j ≠ ⟨s.next⟩ := by intro eq; rw [eq] at high; exact Nat.not_succ_le_self _ high
    exact (Heap.get_other _ _ _ _ ne).trans (fresh _ (by omega))
  have frame : Extends s.heap (buffer r s) := Extends.add addr (cell r)
  obtain ⟨made,ext,pending,pair,avail,room,_,jobs⟩ :=
    factory (caller := r) (opts := {}) (k := s.next+1) (frame.installed live) space free
  have slot := room ⟨s.next+5⟩ (Nat.le_refl _)
  have found : (destination r s).objects ⟨s.next⟩ = some (cell r) := ext.1 _ _ (Heap.get_set ..)
  have ready := matched (r := r) (h := destination r s) (cap := capAt (s.next+1))
    (id := ⟨1⟩) (b := slots) (bs := [0,0,0,0]) (offset := 0) (t := .i32)
    (block := 0) (size := 4) ⟨pending,pair,avail⟩ ⟨q.1,jobs.trans q.2.1,q.2.2⟩ blank
    slot found rfl rfl (.inl rfl) rfl (by decide) rfl
  have ran := ready.2.1
  rw [zero] at ran
  refine ⟨s,⟨install,?_,?_,ran,Heap.get_set ..,ready.2.2.2.trans ?_⟩,ready.2.2.1⟩
  · have shared : Runs (ecmaDispatch r) s.heap (createSharedByteDataBlock 4)
        (DataBlocks.initialized s.heap 0 4) (.ok (.shared 0 4)) := by
      rw [DataBlocks.create_shared]
      exact ⟨0,unused,rfl,rfl⟩
    exact shared.bind_normal (.step (.alloc addr) .done)
  · exact made.bind_normal (.step (.alloc slot) .done)
  · change (s.heap.memoryEvents ++ (List.range 4).map (DataBlocks.initEvent 0)).length + 1 = 5
    rw [log]
    rfl

end Ecma262.Runtime.WaitDelivery
