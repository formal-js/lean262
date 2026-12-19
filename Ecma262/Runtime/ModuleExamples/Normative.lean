module

public import Ecma262.Runtime.ModuleExamples.Tables

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleExamples.Async
open Runner

/-- Keep the original module code, environments, loading history and all
other unrelated slots. Replace only the displayed fields and capability. -/
def update (m : ModuleRecord) (x : Row) (cap : Option PromiseCapability := none) : ModuleRecord :=
  {m with
    status := x.status, dfsAncestorIndex := x.ancestor, cycleRoot := x.root,
    asyncEvaluationOrder := x.order, asyncParentModules := x.parents,
    pendingAsyncDependencies := x.pending, evaluationError := x.error,
    topLevelCapability := cap}

theorem read_update (m : ModuleRecord) (x : Row) (cap : Option PromiseCapability) :
    row (update m x cap) = x := rfl

def top : PromiseCapability := ⟨⟨5000⟩,⟨5001⟩,⟨5002⟩⟩
def onceId : RecordId := ⟨5000⟩

def recordsAtD (base : Heap) (ms : ModuleId → ModuleRecord) : Heap :=
  let h := base.setModule a (update (ms a) startA (some top))
  let h := h.setModule b (update (ms b) readyB)
  let h := h.setModule c (update (ms c) readyC)
  let h := h.setModule d (update (ms d) (finished startD))
  h.setModule e (update (ms e) (finished startE))

/-- A pending top-level promise with its two built-in resolving functions.
The shared once record is consumed by the call on the rejection branch. -/
def capability (r : Realm) (base : Heap) : Heap :=
  let h := {base with promiseRecords := fun id =>
    if id = onceId then some (.once (some top.promise)) else base.promiseRecords id}
  let h := h.set top.promise {base := Ordinary.create (some r.promiseProto),promise := some {}}
  let f := fun reject => builtinCell r (.promiseClosure (.resolve onceId reject)) (some r.functionProto)
  (h.set top.resolve (f false)).set top.reject (f true)

def beforeRejection (r : Realm) (base : Heap) (ms : ModuleId → ModuleRecord) :=
  recordsAtD (capability r base) ms

theorem afterD_fields (r : Realm) (base : Heap) (ms : ModuleId → ModuleRecord) :
    snapshot (beforeRejection r base ms) 5 top.promise = some afterD := rfl

def rejection (r : Realm) (base : Heap) (ms : ModuleId → ModuleRecord) :=
  evaluate (ecmaDispatch r) 64 {} (beforeRejection r base ms)
    (asyncModuleExecutionRejected c .null)

def observed {P : Heap → Outcome Unit → Prop} (result : Search P) : Option Snapshot :=
  match result with
  | .ok ⟨h,.ok _,_,_⟩ => snapshot h 5 top.promise
  | _ => none

theorem observed_sound {P : Heap → Outcome Unit → Prop} {result : Search P} {x : Snapshot}
    (found : observed result = some x) : ∃ h, P h (.ok ()) ∧ snapshot h 5 top.promise = some x := by
  cases result with
  | error => contradiction
  | ok ans =>
    obtain ⟨h,out,_,proof⟩ := ans
    cases out with
    | error => contradiction
    | ok => exact ⟨h,proof,found⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem rejection_fields (r : Realm) (base : Heap) (ms : ModuleId → ModuleRecord) :
    observed (rejection r base ms) = some (rejected false) := by rfl

def fulfill (r : Realm) (m : ModuleId) :=
  asyncModuleExecutionFulfilled r (fun id cap => executeModule id cap) m

/-- Avoid unfolding the well-founded implementation of mergeSort
inside kernel reductions. The standard identity law for sorted lists
applies to the ready lists in these examples. -/
private def ordered (xs : List (Nat × ModuleId)) : List ModuleId :=
  if xs.Pairwise (fun a b => decide (a.1 ≤ b.1) = true) then xs.map Prod.snd
  else ModuleEval.orderedIds xs

private theorem ordered_eq : ModuleEval.orderedIds = ordered := by
  funext xs
  unfold ordered
  split
  · rename_i h
    unfold ModuleEval.orderedIds
    rw [List.mergeSort_of_pairwise h]
  · rfl

def thenFinishB (r : Realm) {P : Heap → Outcome Unit → Prop} (first : Search P) :
    Option Snapshot :=
  match first with
  | .ok ⟨h,.ok _,s,_⟩ => observed (evaluate (ecmaDispatch r) 64 s h (fulfill r b))
  | _ => none

/-- The same initial state as table 3. C rejects, A's actual built-in
reject function runs, then B successfully completes. The second call
cannot schedule A because A is its own errored cycle root. -/
theorem rejects_then_finishes (r : Realm) (base : Heap) (ms : ModuleId → ModuleRecord) :
    let start := beforeRejection r base ms
    ∃ mid last,
      Runs (ecmaDispatch r) start (asyncModuleExecutionRejected c .null) mid (.ok ()) ∧
      snapshot mid 5 top.promise = some (rejected false) ∧
      Runs (ecmaDispatch r) mid (fulfill r b) last (.ok ()) ∧
      snapshot last 5 top.promise = some (rejected true) := by
  have first := rejection_fields r base ms
  have second : thenFinishB r (rejection r base ms) = some (rejected true) := by
    unfold thenFinishB fulfill asyncModuleExecutionFulfilled ModuleEval.sortAncestors
    rw [ordered_eq]
    rfl
  generalize rejection r base ms = result at first second
  cases result with
  | error => contradiction
  | ok ans =>
    obtain ⟨h,out,s,proof⟩ := ans
    cases out with
    | error => contradiction
    | ok =>
      obtain ⟨last,ran,seen⟩ := observed_sound
        (result := evaluate (ecmaDispatch r) 64 s h (fulfill r b)) second
      exact ⟨h,last,proof,first,ran,seen⟩

/-- The conflicting entries are quoted separately. Table 7 shows
an evaluated A with no exception and a count of 1. Table 8 changes
the count to 0. Table 9 gives A and B their earlier numeric orders. -/
def table7A : Row := {finished startA with pending := some 1}
def table8A : Row := {finished startA (some .null) with pending := some 0}
def table9A : Row := {table8A with order := .order 4}
def table9B : Row := {finished readyB with order := .order 1}

theorem failure_tables_disagree :
    (rejected false).fields[0]? ≠ some table7A ∧
    (rejected false).fields[0]? ≠ some table8A ∧
    (rejected true).fields[0]? ≠ some table9A ∧
    (rejected true).fields[1]? ≠ some table9B := by decide

def state (r : Realm) (base : Heap) (ms : ModuleId → ModuleRecord)
    (xa xb xc xd xe : Row) : Heap :=
  let h := (capability r base).setModule a (update (ms a) xa (some top))
  let h := h.setModule b (update (ms b) xb)
  let h := h.setModule c (update (ms c) xc)
  let h := h.setModule d (update (ms d) xd)
  h.setModule e (update (ms e) xe)

/-- E and C finish without making any parent ready. A's final fulfillment
resolves the top-level promise with undefined. -/
theorem finishes_E (r : Realm) (h : Heap) (ms : ModuleId → ModuleRecord) :
    let start := state r h ms startA startB startC startD startE
    snapshot start 5 top.promise = some launched ∧
    ∃ last, Runs (ecmaDispatch r) start (fulfill r e) last (.ok ()) ∧
      snapshot last 5 top.promise = some afterE := by
  intro start
  refine ⟨rfl,observed_sound (result := evaluate (ecmaDispatch r) 64 {} start (fulfill r e)) ?_⟩
  unfold fulfill asyncModuleExecutionFulfilled ModuleEval.sortAncestors
  rw [ordered_eq]
  rfl

theorem finishes_C (r : Realm) (h : Heap) (ms : ModuleId → ModuleRecord) :
    let start := beforeRejection r h ms
    snapshot start 5 top.promise = some afterD ∧
    ∃ last, Runs (ecmaDispatch r) start (fulfill r c) last (.ok ()) ∧
      snapshot last 5 top.promise = some afterC := by
  intro start
  refine ⟨rfl,observed_sound (result := evaluate (ecmaDispatch r) 64 {} start (fulfill r c)) ?_⟩
  unfold fulfill asyncModuleExecutionFulfilled ModuleEval.sortAncestors
  rw [ordered_eq]
  rfl

theorem finishes_A (r : Realm) (h : Heap) (ms : ModuleId → ModuleRecord) :
    let start := state r h ms readyA (finished readyB) (finished readyC)
      (finished startD) (finished startE)
    snapshot start 5 top.promise = some afterB ∧
    ∃ last, Runs (ecmaDispatch r) start (fulfill r a) last (.ok ()) ∧
      snapshot last 5 top.promise = some afterA := by
  intro start
  refine ⟨rfl,observed_sound (result := evaluate (ecmaDispatch r) 64 {} start (fulfill r a)) ?_⟩
  unfold fulfill asyncModuleExecutionFulfilled ModuleEval.sortAncestors
  rw [ordered_eq]
  rfl

/-- The portion of AsyncModuleExecutionFulfilled from setting the done
flag up to the loop over sortedExecList. -/
def ready (m : ModuleId) : Program (List ModuleId) := do
  ModuleEval.finishAsync m (← readModule m)
  ModuleEval.sortAncestors (← gatherAvailableAncestors m)

def sourceRecords (r : Realm) (tree : ModuleId → Grammar.Node)
    (entries : ModuleId → Grammar.ModuleSyntax) (m : ModuleId) : ModuleRecord :=
  {realm := r,code := .source (tree m) (entries m) true}

def listResult {P : Heap → Outcome (List ModuleId) → Prop} (result : Search P) :
    Option (List ModuleId × Snapshot) :=
  match result with
  | .ok ⟨h,.ok ids,_,_⟩ => (snapshot h 5 top.promise).map fun x => (ids,x)
  | _ => none

theorem listResult_sound {P : Heap → Outcome (List ModuleId) → Prop} {result : Search P}
    {ids : List ModuleId} {x : Snapshot}
    (found : listResult result = some (ids,x)) :
    ∃ h, P h (.ok ids) ∧ snapshot h 5 top.promise = some x := by
  cases result with
  | error => contradiction
  | ok ans =>
    obtain ⟨h,out,_,proof⟩ := ans
    cases out with
    | error => contradiction
    | ok =>
      simp only [listResult,Option.map_eq_some_iff,Prod.mk.injEq] at found
      obtain ⟨_,seen,rfl,rfl⟩ := found
      exact ⟨h,proof,seen⟩

theorem ready_after_D (r : Realm) (h : Heap) (tree : ModuleId → Grammar.Node)
    (entries : ModuleId → Grammar.ModuleSyntax) :
    let start := state r h (sourceRecords r tree entries) startA startB
      (waiting 3 [a] 1) startD (finished startE)
    snapshot start 5 top.promise = some afterE ∧
    ∃ last, Runs (ecmaDispatch r) start (ready d) last (.ok [b,c]) ∧
      snapshot last 5 top.promise = some afterD := by
  intro start
  refine ⟨rfl,listResult_sound (result := evaluate (ecmaDispatch r) 64 {} start (ready d)) ?_⟩
  unfold ready ModuleEval.sortAncestors
  rw [ordered_eq]
  rfl

theorem ready_after_B (r : Realm) (h : Heap) (tree : ModuleId → Grammar.Node)
    (entries : ModuleId → Grammar.ModuleSyntax) :
    let start := state r h (sourceRecords r tree entries) (waiting 4 [] 1)
      readyB (finished readyC) (finished startD) (finished startE)
    snapshot start 5 top.promise = some afterC ∧
    ∃ last, Runs (ecmaDispatch r) start (ready b) last (.ok [a]) ∧
      snapshot last 5 top.promise = some afterB := by
  intro start
  refine ⟨rfl,listResult_sound (result := evaluate (ecmaDispatch r) 64 {} start (ready b)) ?_⟩
  unfold ready ModuleEval.sortAncestors
  rw [ordered_eq]
  rfl

end Ecma262.Runtime.ModuleExamples.Async
