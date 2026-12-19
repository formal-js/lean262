import Ecma262.Runtime.AtomicsValidity
import Checks.AtomicsAudit
import Checks.AtomicModification

namespace Checks.AtomicsValidity
open Ecma262 Runtime Memory Runner Runtime.AtomicsAudit Runtime.AtomicsValidity
open Checks.AtomicModification (bytes view region)
open WeakConstructors (enter)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 4096

def start (h : Heap) : Heap :=
  {h with memoryEvents := [], growthCalls := [], waiters := {}, sharedBlocks := fun _ => none}

def setup : Program (List Value) := do
  let data ← createSharedByteDataBlock 1
  let b ← alloc (bytes data)
  let o ← alloc (view b)
  return [.object o,.undefined,.number .one]

def runBoth (r : Realm) : Program Value :=
  setup.bind fun args => (publicCall r (.main .store) args).bind fun _ =>
    publicCall r (.main .load) args

def args (o : ObjectId) := [Value.object o,.undefined,.number .one]
def ready (h : Heap) (b o : ObjectId) :=
  ((DataBlocks.initialized (start h) 0 1).set b (bytes (.shared 0 1))).set o (view b)
def storeEvent : MemoryEntry := ⟨.write region .sc true [1],[]⟩
def loadEvent : MemoryEntry := ⟨.read region true true,[1]⟩
def stored (h : Heap) (b o : ObjectId) := DataBlocks.emit (ready h b o) [storeEvent]
def finish (h : Heap) (b o : ObjectId) := DataBlocks.emit (stored h b o) [loadEvent]
def dispatch (r : Realm) := ecmaDispatch r {} {}
def one : Value := .number (.ofInt 1)

variable {h : Heap} {r : Realm} {b o : ObjectId}

theorem run (installed : Installed r h) (buf : h.objects b = none) (obj : h.objects o = none)
    (sep : b ≠ o) :
    let d := dispatch r
    Runs d (start h) setup (ready h b o) (.ok (args o)) ∧
    Installed r (ready h b o) ∧
    Runs d (ready h b o) (publicCall r (.main .store) (args o)) (stored h b o) (.ok one) ∧
    Installed r (stored h b o) ∧
    Runs d (stored h b o) (publicCall r (.main .load) (args o)) (finish h b o) (.ok one) := by
  intro d
  let init := DataBlocks.initialized (start h) 0 1
  have space : (init.set b (bytes (.shared 0 1))).objects o = none :=
    (Heap.get_other _ _ _ _ sep.symm).trans obj
  have saved : (ready h b o).objects b = some (bytes (.shared 0 1)) :=
    (Heap.get_other _ _ _ _ sep).trans (Heap.get_set ..)
  have live : (ready h b o).objects o = some (view b) := Heap.get_set ..
  have linked : Installed r init := installed.after fun _ _ => rfl
  have readyImpl : Installed r (ready h b o) := (linked.fresh buf _).fresh space _
  have storedImpl : Installed r (stored h b o) := readyImpl.after fun _ _ => rfl
  refine ⟨?_,readyImpl,?_,storedImpl,?_⟩
  · have allocated : Runs d (start h) (createSharedByteDataBlock 1) init (.ok (.shared 0 1)) :=
      (DataBlocks.create_shared 1).mpr ⟨0,rfl,rfl,rfl⟩
    exact allocated.bind_normal (.step (.alloc buf) (.step (.alloc space) .done))
  · obtain ⟨fn,link⟩ := readyImpl.methods (.main .store)
    let body := enter (ready h b o) r fn
    refine (readyImpl.success link).mpr ⟨DataBlocks.emit body [storeEvent],?_,rfl⟩
    refine .step (.read live) (.step (.read saved) (.step .resolve ?_))
    refine .step (.read saved) (.step .resolve ?_)
    refine .step (.read live) (.step (.read saved) (.step .resolve ?_))
    refine .step (.read saved) (.step .resolve (.step .resolve ?_))
    refine .step (.read saved) (.step .resolve (.step .resolve (.step .agent ?_)))
    have enc : Buffer.numericToRawBytes canonicalNaN 0 .u8 (.number (.ofInt 1)) true rfl = [1] :=
      by decide +kernel
    unfold storeEvent
    rw [← enc]
    exact .step (.recordWrite (congrArg List.length enc)) .done
  · obtain ⟨fn,link⟩ := storedImpl.methods (.main .load)
    let body := enter (stored h b o) r fn
    refine (storedImpl.success link).mpr ⟨DataBlocks.emit body [loadEvent],?_,rfl⟩
    refine .step (.read live) (.step (.read saved) (.step .resolve ?_))
    refine .step (.read saved) (.step .resolve ?_)
    refine .step (.read live) (.step (.read saved) (.step .resolve ?_))
    refine .step (.read saved) (.step .resolve (.step .resolve ?_))
    refine .step (.read saved) (.step .resolve (.step .resolve ?_))
    exact .step (.recordRead (chosen := [1]) rfl) (.step .agent .done)

def full : List MemoryEntry :=
  [DataBlocks.initEvent 0 0,⟨.host,[]⟩,storeEvent,⟨.host,[]⟩,loadEvent]
def logs (a : Nat) := if a = 0 then full else []
def sources (i : Fin 5) : List (Fin 5) := if i = 4 then [2] else []
def graph : Execution (Fin 5) := Single.candidate 0 full sources

theorem localLog : Sequential.Local graph := ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ => id,fun _ _ => id⟩
theorem valid : graph.Valid := (Sequential.check_iff localLog).mp (by decide +kernel)

def witness : ExecutionWitness graph :=
  Sequential.witness localLog (agent := 0) (fun _ => rfl) valid true
    (by intro e; match e with | 0 | 1 | 2 | 3 | 4 => intro bad; contradiction)
    (by intro e region; match e with
        | 0 | 1 | 2 | 3 | 4 => intro reg; first | contradiction | (cases reg; intros; rfl))

theorem generated : Runtime.Generated graph logs := by
  constructor
  · intro a i m hit
    unfold logs at hit
    split at hit
    · rename_i eq
      obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
      exact ⟨⟨i,lt⟩,eq.symm,rfl,rfl,fun _ => rfl⟩
    · simp at hit
  · intro e
    exact ⟨full.get e,List.getElem?_eq_getElem e.isLt,rfl,fun _ => rfl⟩

variable (installed : Installed r h) (buf : h.objects b = none)
  (obj : h.objects o = none) (sep : b ≠ o)

def agent : AgentRun :=
  let steps := run installed buf obj sep
  ⟨Value,dispatch r,start h,finish h b o,runBoth r,.ok one,rfl,rfl,
    steps.1.bind_normal (steps.2.2.1.bind_normal steps.2.2.2.2)⟩

def joint : CompletedRuns witness (Platform.ofSettings {}) (Single.runs (agent installed buf obj sep)) := by
  let a := agent installed buf obj sep
  refine ⟨?_,?_,logs,?_,generated,Growth.noHooks _ valid ?_,?_,?_,?_⟩
  · intro i
    change i ∈ [a.dispatch.host.agentSignifier] ↔ ∃ run, Single.runs a i = some run
    simp [Single.runs_iff]
  · intro i run live
    obtain ⟨rfl,rfl⟩ := (Single.runs_iff ..).mp live
    exact ⟨rfl,rfl,rfl⟩
  · intro i
    rw [Single.logs]
    change (logs i).filter operationalEntry = if i = 0 then a.finish.memoryEvents else []
    unfold logs
    split <;> rfl
  · intro i s live
    cases ((Single.runs_iff ..).mp live).2
    rfl
  · intro i j s t _ si tj _ _
    exact ((Single.runs_iff ..).mp si).1.trans ((Single.runs_iff ..).mp tj).1.symm
  · intro i j s t _ _ _ si tj hi hj
    cases ((Single.runs_iff ..).mp si).2
    cases ((Single.runs_iff ..).mp tj).2
    exact Option.some.inj (hi.symm.trans hj)
  · intro e reg seen
    refine ⟨a,1,Single.own _,?_⟩
    match e with
    | 0 | 1 | 2 | 3 | 4 => first | contradiction | (cases seen; exact ⟨rfl,by decide⟩)

/-- An actual installed store and load in a completed run. The operational
indices are 1 and 2, while their full EventList indices are 2 and 4.
The intervening host positions must not shift either observed value. -/
theorem observed :
    let j := joint installed buf obj sep
    let d := dispatch r
    Runs d (start h) (runBoth r) (finish h b o) (.ok one) ∧
    Store j 0 1 region [1] ∧ Only j 0 2 region [1] ∧
    At j 0 1 storeEvent 2 ∧ Read j 0 2 loadEvent 4 region [1] ∧
    graph.sources 4 = [2] ∧ graph.hb 2 4 ∧
    (∀ mo, graph.memoryOrder mo → mo 2 4) := by
  intro j d
  let a := agent installed buf obj sep
  have tail : Cut (Single.runs a) d (finish h b o) := ⟨a,Single.own _,rfl,List.prefix_refl _⟩
  have pre := tail.before (run installed buf obj sep).2.2.2.2
  have wrote : Store j 0 1 region [1] := pre.store (h := ready h b o) j rfl
  have read : Only j 0 2 region [1] := tail.only (h := stored h b o) j rfl
  refine ⟨a.evaluates,wrote,read,?_⟩
  obtain ⟨w,write,_,_,_⟩ := wrote
  obtain ⟨e,sample,_,_⟩ := read
  have eqW : 2 = w := write.unique 2 rfl (by intro bad; contradiction) rfl
  have eqE : 4 = e := sample.unique 4 rfl (by intro bad; contradiction) rfl
  subst w e
  have vis := sample.from_store write (by exact .head _) rfl (by
    intro f mem
    change f ∈ ([2] : List (Fin 5)) at mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl,trivial⟩)
  exact ⟨write,sample,rfl,vis.2.1,fun mo order => (vis.2.2 mo order).1⟩

open Runtime.RealmLayout RealmStages in
theorem initialized (p : Policies) :
    let r := realm p
    ∃ s t : RealmStages.State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent s t ∧
      let b := ObjectId.mk t.next
      let o := ObjectId.mk (t.next+1)
      Runs (dispatch r) (start t.heap) (runBoth r) (finish t.heap b o) (.ok one) ∧
      ∃ participants, ∃ j : CompletedRuns witness (Platform.ofSettings {}) participants,
        At j 0 1 storeEvent 2 ∧ Read j 0 2 loadEvent 4 region [1] := by
  intro r
  obtain ⟨s,t,boot,linked,_⟩ := Checks.AtomicsAudit.default_waits p {} {} none
  refine ⟨s,t,boot,?_⟩
  intro b o
  have free : t.heap.objects b = none := boot.free _ (Nat.le_refl _)
  have fresh : t.heap.objects o = none := boot.free _ (by dsimp [o]; omega)
  have distinct : b ≠ o := by simp [o,b]
  obtain ⟨go,_,_,write,sample,_⟩ := observed linked free fresh distinct
  exact ⟨go,_,_,write,sample⟩

end Checks.AtomicsValidity
