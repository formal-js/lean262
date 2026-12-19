import Ecma262.Runtime.AtomicsAudit
import Checks.AtomicWait
import Ecma262.Runtime.Runner.History
import Ecma262.Runtime.DataBlocks.Shared
import Checks.Constructors

namespace Checks.AtomicsAudit
open Ecma262 Runtime RealmLayout RealmStages
open Runtime.AtomicsAudit
open WeakConstructors (enter)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2200

variable {r : Realm} {h final : Heap} {o b err : ObjectId} {host : Host} {δ : Dispatch}
  {opts : ScriptSyntax.Options} {policy : Option Sort.Policy} {v : Value}

/-- Every successfully initialized default realm exposes the public methods
through the actual property reads and calls. Calling any wait method
without arguments reifies a fresh TypeError in the builtin's realm. -/
theorem default_waits (p : Policies) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) :
    let r := realm p
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      Installed r b.heap ∧ ∀ op ∈ [.wait,.notify,.waitAsync],
      Runs (ecmaDispatch r opts host policy) b.heap (publicCall r op [])
        (b.heap.set ⟨b.next⟩ (errorCell (r.errorProto (.native .typeError))))
        (.error (.thrown (.object ⟨b.next⟩))) := by
  intro r
  obtain ⟨a,b,boot,rest⟩ := Constructors.initialized p
  have atomics : Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  refine ⟨_,_,boot,atomics,?_⟩
  intro op listed
  apply atomics.fault (boot.free _ (Nat.le_refl _))
  intro f
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl <;> exact .done

theorem forbidden (installed : Installed r h) (space : h.objects err = none)
    (obj : h.objects o = some (AtomicWait.view b))
    (mem : h.objects b = some (AtomicWait.buffer (.shared 0 4))) :
    Runs (ecmaDispatch r opts {host with agentCanSuspend := false} policy)
      h (publicCall r .wait [.object o])
      (h.set err (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object err))) := by
  apply installed.fault space
  intro f
  exact AtomicWait.cannot_suspend (ecmaDispatch r opts host policy) r (enter h r f) _ _ obj mem

theorem order (installed : Installed r h) (space : h.objects err = none)
    (obj : h.objects o = some (AtomicWait.view b))
    (mem : h.objects b = some (AtomicWait.buffer AtomicWait.localBlock)) :
    let d := ecmaDispatch r opts host policy
    Runs d h (publicCall r .wait [.object o,.number .one])
        (h.set err (errorCell (r.errorProto (.native .typeError))))
        (.error (.thrown (.object err))) ∧
    Runs d h (publicCall r .notify [.object o,.number .one])
        (h.set err (errorCell (r.errorProto (.native .rangeError))))
        (.error (.thrown (.object err))) ∧
    Runs d h (publicCall r .notify [.object o,.undefined,.bigint 1])
        (h.set err (errorCell (r.errorProto (.native .typeError))))
        (.error (.thrown (.object err))) ∧
    Runs d h (publicCall r .notify [.object o]) h (.ok (.number .zero)) := by
  intro d
  refine ⟨installed.fault space ?_,installed.fault space ?_,installed.fault space ?_,?_⟩
  · exact fun f => AtomicWait.wait_shared_before_index d r (enter h r f) o b obj mem
  · exact fun f => AtomicWait.notify_index_before_shared d r (enter h r f) o b obj mem
  · exact fun f => AtomicWait.notify_count_before_shared d r (enter h r f) o b obj mem
  · obtain ⟨f,link⟩ := installed.methods .notify
    exact (installed.success link).mpr ⟨_,AtomicWait.notify_unshared d r (enter h r f) o b obj mem,rfl⟩

def epoch : Date.Time := ⟨0,by decide⟩
def syncHost (a : Nat) : Host where
  agentSignifier := a
  clock := some (fun _ => epoch)
  isolatedWaiters := true

open Memory.Waiters
def stale (a : Nat) : Record := ⟨a,none,some Time.zero,.ok⟩
def sleeping (a : Nat) :=
  let loc := AtomicWait.loc
  ((AtomicWait.acquired a).addWaiter loc (stale a)).suspendThisAgent a 9 loc (stale a)

def clean (h : Heap) : Heap := DataBlocks.initialized {h with memoryEvents := [],waiters := {}} 0 8

def finish (h : Heap) (a : Nat) : Heap :=
  {clean h with
    waiters := ((sleeping a).resume a 10 AtomicWait.loc).leaveCriticalSection a 11 AtomicWait.loc
    memoryEvents := (clean h).memoryEvents ++ [⟨.read ⟨0,0,8⟩ true true,[0,0,0,0,0,0,0,0]⟩,⟨.synchronize,[]⟩,
      ⟨.synchronize,[]⟩,⟨.synchronize,[]⟩]
    timeReads := h.timeReads + 2
    waitCount := h.waitCount + 1}


def zeroArguments (o : ObjectId) : List Value := [.object o,.undefined,.bigint 0,.number .zero]

theorem zeroWait (h : Heap) (a : Nat) (opts : ScriptSyntax.Options) (policy : Option Sort.Policy)
    (obj : h.objects o = some (AtomicWait.bigView b)) (mem : h.objects b = some AtomicWait.bigBuffer) :
    Runs (ecmaDispatch r opts (syncHost a) policy) (clean h) (atomicWait r (zeroArguments o)) (finish h a) (.ok (.string (lit "ok"))) := by
  refine .step (.read obj) (.step (.read mem) (.step .resolve ?_))
  refine .step (.read mem) (.step .resolve ?_)
  refine .step (.read mem) (.step .resolve ?_)
  refine .step .agentCanSuspend ?_
  refine .step (.read mem) (.step .resolve (.step .resolve ?_))
  have actor : (syncHost a).agentSignifier = a := by rfl
  refine .step (.waiter (.localStep trivial)
    (.enter rfl ⟨fun _ => by simp [clean,DataBlocks.initialized,DataBlocks.emit,DataBlocks.install,State.owner,State.owners],rfl⟩ (fun _ h => by cases h))) ?_
  refine .step (.read mem) (.step .resolve (.step .resolve ?_))
  refine .step (.recordRead (chosen := [0,0,0,0,0,0,0,0]) rfl) (.step .agent ?_)
  have clock : (syncHost a).clock = some (fun _ => epoch) := by rfl
  refine .step .agentSignifier (.step (.now clock) (.step .waitPadding ?_))
  refine .step .resolve ?_
  refine .step (.waiter (.localStep ⟨actor.symm,rfl⟩)
    (.add ⟨rfl,rfl⟩ (by intros w mem; cases mem))) ?_
  refine .step (.waiter (.localStep trivial) (.suspend ⟨rfl,rfl⟩
    rfl (.head _) actor.symm rfl (by rfl) (fun _ m => by cases m))) ?_
  have free : (sleeping a).Free a AtomicWait.loc := by
    refine ⟨?_,rfl⟩
    intro k
    by_cases same : k = AtomicWait.loc <;>
      simp [State.owner,State.owners,sleeping,State.suspendThisAgent,State.setSleep,
        State.leaveCriticalSection,State.addWaiter,State.setWaiters,AtomicWait.acquired,
        AtomicWait.empty,State.enterCriticalSection,State.modify,same]
  have fresh : (sleeping a).Fresh a 10 := by
    change ∀ e ∈ [Sync.mk a 9], e.agent = a → e.index < 10
    simp
  have sleep : (sleeping a).sleeping a = some ⟨AtomicWait.loc,stale a,false⟩ := by
    simp [sleeping,State.suspendThisAgent,State.setSleep,State.modify]
  refine .step (.resumeTimeout (.now clock)
    (.waiter (.localStep ⟨epoch,rfl⟩)
      (.resume (sl := ⟨AtomicWait.loc,stale a,false⟩)
        sleep rfl rfl (.timeout rfl (.inr ⟨rfl,rfl⟩))
        free fresh))) ?_
  have last : ((sleeping a).resume a 10 AtomicWait.loc).Fresh a 11 := by
    change ∀ e ∈ [Sync.mk a 9,Sync.mk a 10], e.agent = a → e.index < 11
    simp
  have awake : ((sleeping a).resume a 10 AtomicWait.loc).sleeping a = none := by
    simp [State.resume,State.setSleep,State.modify]
  refine .step (.waiter (.localStep trivial)
    (.leave ⟨rfl,awake⟩ rfl last)) ?_
  exact .done

theorem stalled (h : Heap) (a : Nat)
    (obj : h.objects o = some (AtomicWait.bigView b)) (mem : h.objects b = some AtomicWait.bigBuffer) :
    ¬ Runs (ecmaDispatch r opts (syncHost a) policy) (finish h a)
      (atomicNotify r [.object o]) final (.ok v) := by
  let d := ecmaDispatch r opts (syncHost a) policy
  intro go
  have staleQueue : ((finish h a).waiters.lists AtomicWait.loc).waiters =
      [record d .blocking (some Time.zero)] := rfl
  have awake : (finish h a).waiters.sleeping d.host.agentSignifier = none := by
    change ((sleeping a).resume a 10 AtomicWait.loc).sleeping a = none
    simp [State.resume,State.setSleep,State.modify]
  cases go with
  | step cmd t₁ =>
    obtain ⟨_,found,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
    cases Option.some.inj (obj.symm.trans found)
    cases t₁ with
    | step cmd t₂ =>
      obtain ⟨_,found,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases Option.some.inj (mem.symm.trans found)
      cases t₂ with
      | step cmd t₃ =>
        obtain ⟨rfl,_,eq,rfl⟩ := effect cmd
        cases eq
        cases t₃ with
        | step cmd t₄ =>
          obtain ⟨_,found,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
          cases Option.some.inj (mem.symm.trans found)
          cases t₄ with
          | step cmd t₅ =>
            obtain ⟨rfl,_,eq,rfl⟩ := effect cmd
            cases eq
            cases t₅ with
            | step cmd t₆ =>
              obtain ⟨_,found,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
              cases Option.some.inj (mem.symm.trans found)
              cases t₆ with
              | step cmd t₇ =>
                obtain ⟨rfl,_,eq,rfl⟩ := effect cmd
                cases eq
                cases t₇ with
                | step cmd t₈ =>
                  obtain ⟨rfl,_,eq,rfl⟩ := effect cmd
                  cases eq
                  exact no_notify (count := none) rfl awake staleQueue (by decide)
                    ((queue_iff (δ := d) (k := AtomicWait.loc) (count := none)).mp t₈)

/-- A regression for the literal algorithms on an isolated BigInt64Array.
The shared block is initialized with eight writes before the SC read.
The stale record prevents the next notify from completing normally. -/
theorem public_zero (installed : Installed r h) (a : Nat)
    (obj : h.objects o = some (AtomicWait.bigView b)) (mem : h.objects b = some AtomicWait.bigBuffer) :
    let d := ecmaDispatch r opts (syncHost a) policy
    Runs d (clean h) (publicCall r .wait (zeroArguments o)) (finish h a) (.ok (.string (lit "ok"))) ∧
    ∀ stop value, ¬Runs d (finish h a) (publicCall r .notify [.object o]) stop (.ok value) := by
  intro d
  have before : Installed r (clean h) := installed.after (fun _ _ => rfl)
  have after : Installed r (finish h a) := installed.after (fun _ _ => rfl)
  obtain ⟨f,link⟩ := before.methods .wait
  obtain ⟨g,notify⟩ := after.methods .notify
  refine ⟨(before.success link).mpr ⟨_,zeroWait (r := r) (enter h r f) a opts policy obj mem,rfl⟩,?_⟩
  intro stop value run
  obtain ⟨_,body,_⟩ := (after.success notify).mp run
  exact stalled (enter h r g) a obj mem body


def setup (h : Heap) : Heap :=
  (h.set ⟨0⟩ AtomicWait.bigBuffer).set ⟨1⟩ (AtomicWait.bigView ⟨0⟩)

def initializedWait (r : Realm) : Program Value := do
  let block ← createSharedByteDataBlock 8
  let b ← alloc {base := Ordinary.create none, buffer := some {data := some block,byteLength := 8}}
  let o ← alloc (AtomicWait.bigView b)
  atomicWait r (zeroArguments o)

open Runner in
theorem initialized (r : Realm) :
    Runs (ecmaDispatch r {} (syncHost 7)) Runner.empty (initializedWait r)
      (finish (setup Runner.empty) 7) (.ok (.string (lit "ok"))) := by
  have startup : Runs (ecmaDispatch r {} (syncHost 7)) Runner.empty
      (createSharedByteDataBlock 8) (DataBlocks.initialized Runner.empty 0 8) (.ok (.shared 0 8)) :=
    (DataBlocks.create_shared 8).mpr ⟨0,rfl,rfl,rfl⟩
  apply Runs.bind_normal startup
  refine .step (.alloc (o := ⟨0⟩) rfl) (.step (.alloc (o := ⟨1⟩) rfl) ?_)
  exact zeroWait (r := r) (o := ⟨1⟩) (b := ⟨0⟩) (setup Runner.empty) 7 {} none rfl rfl

/-- Eight initialization writes, a NoTear SC read, and three Synchronize
events. The memory model and waiter schedule jointly admit this result. -/
theorem verified (r : Realm) : Runner.Waiters.Verified 7 true (finish (setup Runner.empty) 7) := by
  refine ⟨Runner.Waiters.Trace.runtime rfl (initialized r) .start,?_,
    by decide +kernel,rfl,by decide +kernel⟩
  exact (Runner.Waiters.valid_iff ..).mpr
    ((Memory.Sequential.check_iff (Runner.Single.one ..)).mp (by decide +kernel))

theorem completed (r : Realm) :
    Nonempty (Memory.CompletedRuns (verified r).witness
      (Memory.Platform.ofSettings (syncHost 7).agent)
      (Runner.Single.runs (Runner.Single.pack (initialized r)))) :=
  ⟨(verified r).completed (initialized r)⟩

/-- Use actual function cells from the default installation. Reserve the
next two object identities for a one-element shared BigInt64Array fixture. -/
theorem default_stall (p : Policies) (opts : ScriptSyntax.Options) (policy : Option Sort.Policy) :
    let r := realm p
    let d := ecmaDispatch r opts (syncHost p.agentSignifier) policy
    ∃ a b : RealmStages.State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      let buf := ObjectId.mk b.next
      let ta := ObjectId.mk (b.next+1)
      let base := (b.heap.set buf AtomicWait.bigBuffer).set ta (AtomicWait.bigView buf)
      Runs d (clean base) (publicCall r .wait (zeroArguments ta)) (finish base p.agentSignifier)
        (.ok (.string (lit "ok"))) ∧
      ∀ stop value, ¬Runs d (finish base p.agentSignifier)
        (publicCall r .notify [.object ta]) stop (.ok value) := by
  intro r d
  obtain ⟨a,b,boot,rest⟩ := Constructors.initialized p
  have atomics : Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  refine ⟨a,b,boot,?_⟩
  intro buf ta base
  have fresh : b.heap.objects buf = none := boot.free _ (Nat.le_refl _)
  have separate : ta ≠ buf := by simp [ta,buf]
  have fresh' : (b.heap.set buf AtomicWait.bigBuffer).objects ta = none := by
    rw [Heap.get_other _ _ _ _ separate]
    exact boot.free _ (by dsimp [ta]; omega)
  have installed : Installed r base := (atomics.fresh fresh _).fresh fresh' _
  have buffer : base.objects buf = some AtomicWait.bigBuffer := by
    rw [show base = _ from rfl,Heap.get_other _ _ _ _ separate.symm,Heap.get_set]
  exact public_zero installed _ (Heap.get_set ..) buffer

end Checks.AtomicsAudit
