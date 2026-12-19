module

public import Ecma262.Runtime.ModuleExamples.Imports

@[expose] public section

namespace Ecma262.Runtime.ModuleExamples.Imports

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def srcA (r : Realm) : ModuleRecord := {both r with
    status := .unlinked,loaded := [⟨request .B,b⟩,⟨request .C,c⟩]}
def srcB (r : Realm) : ModuleRecord := {single r .A with status := .unlinked,loaded := [⟨request .A,a⟩]}
def srcC (r : Realm) : ModuleRecord := {leaf r with status := .unlinked}
def laden (base : Heap) (r : Realm) : Heap :=
  let h := {base with envs := Runner.empty.envs, envsBounded := Runner.empty.envsBounded}
  ((h.setModule a (srcA r)).setModule b (srcB r)).setModule c (srcC r)

structure LoadedFields where
  x : Option ModuleRecord
  y : Option ModuleRecord
  z : Option ModuleRecord
  envs : EnvId → Option Environment

def loadedFields (h : Heap) : LoadedFields :=
  ⟨h.modules a,h.modules b,h.modules c,h.envs⟩

def readLoad {P : Heap → Outcome Unit → Prop} (s : Runner.Search P) : Option LoadedFields :=
  match s with
  | .ok ⟨h,.ok _,_,_⟩ => some (loadedFields h)
  | _ => none

theorem preserve {h : Heap} {id : ModuleId} {x : ModuleRecord}
    (live : h.modules id = some x) : h.setModule id x = h := by
  unfold Heap.setModule
  congr 1
  funext i
  split <;> simp_all

theorem loaded_cycle (r : Realm) :
    ∃ h, Runs (dispatch r true) (initialHeap r true) (load r) (laden h r) (.ok ()) := by
  have result : readLoad (Runner.evaluate (dispatch r true) 128 {} (initialHeap r true)
    (load r)) = some ⟨some (srcA r),some (srcB r),some (srcC r),Runner.empty.envs⟩ := by rfl
  generalize Runner.evaluate _ _ _ _ _ = ans at result
  cases ans with
  | error => contradiction
  | ok ans =>
    obtain ⟨h,out,_,proof⟩ := ans
    cases out with
    | error => contradiction
    | ok =>
      simp only [readLoad,loadedFields,Option.some.injEq,LoadedFields.mk.injEq] at result
      obtain ⟨first,second,third,free⟩ := result
      refine ⟨h,?_⟩
      unfold laden
      have same : ({h with envs := Runner.empty.envs, envsBounded := Runner.empty.envsBounded} : Heap) = h := by
        cases h
        simp only [Heap.mk.injEq] at free ⊢
        simp only [free, and_self]
      simp only [same]
      rw [preserve first,preserve second,preserve third]
      exact proof

def linking (src : ModuleRecord) (low : Nat) : ModuleRecord :=
  {src with status := .linking,dfsAncestorIndex := some low}

def prepared (src : ModuleRecord) (id : ModuleId) (env : EnvId) : ModuleRecord :=
  {src with environment := some env,context := some (moduleContext src.realm id env 0)}

def allocateEnv (h : Heap) (src : ModuleRecord) (id : ModuleId) (env : EnvId) :=
  let next := {h with
    envs := fun i => if i = env then some (.module (.create src.realm.globalEnv)) else h.envs i,
    envsBounded := h.envsBounded.update env (.module (.create src.realm.globalEnv))}
  (next.setModule id {src with environment := some env}).setModule id (prepared src id env)

def linked (src : ModuleRecord) (id : ModuleId) (env : EnvId) :=
  {prepared src id env with status := ModuleStatus.linked}

def linkedC (base : Heap) (r : Realm) :=
  let x := linking (srcA r) 0
  let y := linking (srcB r) 0
  let z := linking (srcC r) 2
  let h := (((laden base r).setModule a x).setModule b (linking (srcB r) 1)).setModule b y
  let h := ((allocateEnv h y b ⟨10⟩).setModule a x).setModule c z
  (allocateEnv h z c ⟨11⟩).setModule c (linked z c ⟨11⟩)

def linkedHeap (base : Heap) (r : Realm) :=
  let x := linking (srcA r) 0
  let y := linking (srcB r) 0
  let h := (allocateEnv (linkedC base r) x a ⟨12⟩).setModule b (linked y b ⟨10⟩)
  h.setModule a (linked x a ⟨12⟩)

theorem laden_fields (base : Heap) (r : Realm) :
    edges (laden base r) 3 = some Graph.cycle.edges ∧
    rows (laden base r) 3 = some (initial 3 .unlinked) := ⟨rfl,rfl⟩

def evaluateGraph (r : Realm) :=
  innerModuleEvaluation r (fun id cap => executeModule id cap) (syntheticEvaluate r) a [] 0

theorem envB {δ : Dispatch} {h : Heap} (r : Realm)
    (live : h.modules b = some (linking (srcB r) 0)) (fresh : h.envs ⟨10⟩ = none) :
    Runs δ h (initializeModuleEnvironment b)
      (allocateEnv h (linking (srcB r) 0) b ⟨10⟩) (.ok ()) := by
  exact .step (.readModule live) (.step (.newEnv fresh)
    (.step (.writeModule live) (.step (.readModule rfl) (.step (.writeModule rfl)
    (.step .contexts (.step .replaceContexts (.step .replaceContexts .done)))))))

theorem envC {δ : Dispatch} {h : Heap} (r : Realm)
    (live : h.modules c = some (linking (srcC r) 2)) (fresh : h.envs ⟨11⟩ = none) :
    Runs δ h (initializeModuleEnvironment c)
      (allocateEnv h (linking (srcC r) 2) c ⟨11⟩) (.ok ()) := by
  exact .step (.readModule live) (.step (.newEnv fresh)
    (.step (.writeModule live) (.step (.readModule rfl) (.step (.writeModule rfl)
    (.step .contexts (.step .replaceContexts (.step .replaceContexts .done)))))))

theorem envA {δ : Dispatch} {h : Heap} (r : Realm)
    (live : h.modules a = some (linking (srcA r) 0)) (fresh : h.envs ⟨12⟩ = none) :
    Runs δ h (initializeModuleEnvironment a)
      (allocateEnv h (linking (srcA r) 0) a ⟨12⟩) (.ok ()) := by
  exact .step (.readModule live) (.step (.newEnv fresh)
    (.step (.writeModule live) (.step (.readModule rfl) (.step (.writeModule rfl)
    (.step .contexts (.step .replaceContexts (.step .replaceContexts .done)))))))

/-- At the final visit of A, C has been removed from the stack but
B remains at ancestor index 0. A's successful initialization permits
both open records to close in the same step. -/
theorem close_cycle (δ : Dispatch) (base : Heap) (r : Realm) :
    rows (linkedC base r) 3 = some
      [{ancestor := some 0,status := .linking},{ancestor := some 0,status := .linking},
       {ancestor := some 2,status := .linked}] ∧
    Runs δ (linkedC base r)
      (ModuleLink.step (fun m => initializeModuleEnvironment m) syntheticLink
        ⟨[.visit a 0 []],[b,a],3⟩) (linkedHeap base r) (.ok (.inl ⟨[],[],3⟩)) := by
  refine ⟨rfl,?_⟩
  apply Runs.bind_normal (envA r rfl rfl).capture
  exact .step (.readModule rfl) (.step .resolve
    (.step (.readModule rfl) (.step (.writeModule rfl)
      (.step (.readModule rfl) (.step (.writeModule rfl) .done)))))

/-- A imports B and C. B's back edge keeps it on the stack while C
links. The real InitializeEnvironment runs for B, C, A, allocating
their respective module environments. -/
theorem cycle (base : Heap) (δ : Dispatch) (r : Realm) :
    Runs δ (laden base r) (linkModule a) (linkedHeap base r) (.ok ()) := by
  refine .step (.readModule rfl) (.step (.readModule rfl) ?_)
  refine .loop (h' := linkedHeap base r) (response := .ok ([],.ok 3)) ?_ ?_
  · refine .more (.step (.readModule rfl) (.step (.writeModule rfl) .done)) ?_
    refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
    refine .more (.step (.readModule rfl) (.step (.writeModule rfl) .done)) ?_
    refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
    refine .more (.step (.readModule rfl) .done) ?_
    refine .more (.step (.readModule rfl) (.step (.readModule rfl)
      (.step .resolve (.step .resolve (.step (.writeModule rfl) .done))))) ?_
    refine .more (Runs.bind_normal (envB r rfl rfl).capture
      (.step (.readModule rfl) (.step .resolve .done))) ?_
    refine .more (.step (.readModule rfl) (.step (.readModule rfl)
      (.step .resolve (.step .resolve (.step (.writeModule rfl) .done))))) ?_
    refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
    refine .more (.step (.readModule rfl) (.step (.writeModule rfl) .done)) ?_
    refine .more (Runs.bind_normal (envC r rfl rfl).capture
      (.step (.readModule rfl) (.step .resolve
      (.step (.readModule rfl) (.step (.writeModule rfl) .done))))) ?_
    refine .more (.step (.readModule rfl) .done) ?_
    refine .more (close_cycle δ base r).2 ?_
    exact .stop .done
  · exact .step (.readModule rfl) .done


def evaluating (src : ModuleRecord) (low : Nat) : ModuleRecord :=
  {src with status := .evaluating,dfsAncestorIndex := some low,pendingAsyncDependencies := some 0}

def evaluated (src : ModuleRecord) (root : ModuleId) : ModuleRecord :=
  {src with status := .evaluated,cycleRoot := some root}

def xA (r : Realm) := evaluating (linked (linking (srcA r) 0) a ⟨12⟩) 0
def xB (r : Realm) := evaluating (linked (linking (srcB r) 0) b ⟨10⟩) 0
def xC (r : Realm) := evaluating (linked (linking (srcC r) 2) c ⟨11⟩) 2

def finishedHeap (base : Heap) (r : Realm) :=
  let h := (linkedHeap base r).setModule a (xA r)
  let h := (h.setModule b {xB r with dfsAncestorIndex := some 1}).setModule b (xB r)
  let h := (h.setModule a (xA r)).setModule c (xC r)
  let h := (h.setModule c (evaluated (xC r) c)).setModule b (evaluated (xB r) a)
  h.setModule a (evaluated (xA r) a)

def execute : ModuleEval.Execute := fun m cap => executeModule m cap

theorem runB {δ : Dispatch} {h : Heap} (r : Realm)
    (live : h.modules b = some (xB r))
    (env : h.envs ⟨10⟩ = some (.module (.create r.globalEnv))) :
    Runs δ h (ModuleEval.startExecution r execute b) h (.ok ()) := by
  refine .step (.readModule live) ?_
  apply Runs.expose_normal
  exact .step (.readModule live) (.step .resolve (.step .resolve
    (.step .contexts (.step .replaceContexts
    (.step (.readEnv env) (.step .resolve (.step .replaceContexts .done)))))))

theorem runC {δ : Dispatch} {h : Heap} (r : Realm)
    (live : h.modules c = some (xC r))
    (env : h.envs ⟨11⟩ = some (.module (.create r.globalEnv))) :
    Runs δ h (ModuleEval.startExecution r execute c) h (.ok ()) := by
  refine .step (.readModule live) ?_
  apply Runs.expose_normal
  exact .step (.readModule live) (.step .resolve (.step .resolve
    (.step .contexts (.step .replaceContexts
    (.step (.readEnv env) (.step .resolve (.step .replaceContexts .done)))))))

theorem runA {δ : Dispatch} {h : Heap} (r : Realm)
    (live : h.modules a = some (xA r))
    (env : h.envs ⟨12⟩ = some (.module (.create r.globalEnv))) :
    Runs δ h (ModuleEval.startExecution r execute a) h (.ok ()) := by
  refine .step (.readModule live) ?_
  apply Runs.expose_normal
  exact .step (.readModule live) (.step .resolve (.step .resolve
    (.step .contexts (.step .replaceContexts
    (.step (.readEnv env) (.step .resolve (.step .replaceContexts .done)))))))

theorem stepB {δ : Dispatch} {h : Heap} (r : Realm)
    (live : h.modules b = some (xB r))
    (env : h.envs ⟨10⟩ = some (.module (.create r.globalEnv))) :
    Runs δ h (ModuleEval.step r execute (syntheticEvaluate r)
      ⟨[.dependency a b,.requests a 0 [request .C]],[b,a],2⟩ (.requests b 1 []))
      h (.ok ⟨[.dependency a b,.requests a 0 [request .C]],[b,a],2⟩) := by
  apply Runs.bind_normal (runB r live env)
  exact (.step (.readModule live) .done)

theorem stepC {δ : Dispatch} {h : Heap} (r : Realm)
    (live : h.modules c = some (xC r))
    (env : h.envs ⟨11⟩ = some (.module (.create r.globalEnv))) :
    Runs δ h (ModuleEval.step r execute (syntheticEvaluate r)
      ⟨[.dependency a c,.requests a 0 []],[c,b,a],3⟩ (.requests c 2 []))
      (h.setModule c (evaluated (xC r) c)) (.ok ⟨[.dependency a c,.requests a 0 []],[b,a],3⟩) := by
  apply Runs.bind_normal (runC r live env)
  exact (.step (.readModule live) (.step (.readModule live) (.step (.writeModule live) .done)))

theorem stepA {δ : Dispatch} {h : Heap} (r : Realm)
    (live : h.modules a = some (xA r)) (prior : h.modules b = some (xB r))
    (env : h.envs ⟨12⟩ = some (.module (.create r.globalEnv))) :
    Runs δ h (ModuleEval.step r execute (syntheticEvaluate r)
      ⟨[],[b,a],3⟩ (.requests a 0 []))
      ((h.setModule b (evaluated (xB r) a)).setModule a (evaluated (xA r) a)) (.ok ⟨[],[],3⟩) := by
  apply Runs.bind_normal (runA r live env)
  exact (.step (.readModule live) (.step (.readModule prior) (.step (.writeModule prior) (.step (.readModule live) (.step (.writeModule live) .done)))))

/-- B is executed before C but does not leave the open component.
C closes its own component. A closes B and then itself. -/
theorem evaluate_cycle (base : Heap) (δ : Dispatch) (r : Realm) :
    Runs δ (linkedHeap base r) (evaluateGraph r) (finishedHeap base r) (.ok ([],.ok 3)) := by
  refine .loop ?_ .done
  refine .more (.step (.readModule rfl) (.step (.writeModule rfl) .done)) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule rfl) (.step (.writeModule rfl) .done)) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule rfl) .done) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl)
    (.step (.writeModule rfl) (.step (.readModule rfl) .done)))) ?_
  refine .more (Runs.bind_normal (stepB r rfl rfl).capture .done) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl)
    (.step (.writeModule rfl) (.step (.readModule rfl) .done)))) ?_
  refine .more (.step (.readModule rfl) (.step .resolve .done)) ?_
  refine .more (.step (.readModule rfl) (.step (.writeModule rfl) .done)) ?_
  refine .more (Runs.bind_normal (stepC r rfl rfl).capture .done) ?_
  refine .more (.step (.readModule rfl) (.step (.readModule rfl) (.step (.readModule rfl) .done))) ?_
  refine .more (Runs.bind_normal (stepA r rfl rfl rfl).capture .done) ?_
  exact .stop .done

theorem course (r : Realm) :
    let δ := dispatch r true
    ∃ base, Runs δ (initialHeap r true) (load r) (laden base r) (.ok ()) ∧
    rows (laden base r) 3 = some (initial 3 .unlinked) ∧
    Runs δ (laden base r) (linkModule a) (linkedHeap base r) (.ok ()) ∧
    rows (linkedHeap base r) 3 = some (Graph.cycle.afterLink false) ∧
    Runs δ (linkedHeap base r) (evaluateGraph r) (finishedHeap base r) (.ok ([],.ok 3)) ∧
    rows (finishedHeap base r) 3 = some (syncEnd true false).fields := by
  obtain ⟨base,run⟩ := loaded_cycle r
  exact ⟨base,run,rfl,cycle base _ r,rfl,evaluate_cycle base _ r,rfl⟩

end Ecma262.Runtime.ModuleExamples.Imports
