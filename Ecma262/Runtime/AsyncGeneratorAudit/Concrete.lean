module

public import Ecma262.Runtime.AsyncGeneratorAudit.Methods

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AsyncGeneratorAudit
open ReferenceRecords
open AsyncGenerator (Phase)
open ArgumentAudit (followed_assoc)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {δ : Dispatch} {r initial : Realm} {h m f : Heap} {g id : ObjectId}
  {c : Cell} {s : GeneratorSlots} {op : GeneratorMethod} {v : Value}
  {cap : PromiseCapability} {q : List GeneratorRequest} {req : GeneratorRequest}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

open PromiseAudit.States (finish factory vacant capAt Available Pair delivered send Spent)
open RealmStages (Clear)
variable {i k j : Nat}

def reentered (r : Realm) (h : Heap) (g : ObjectId) (c : Cell) (s : GeneratorSlots)
    (op : GeneratorMethod) (v : Value) (k j : Nat) :=
  store (finish r h k j) g c {s with queue := s.queue ++ [⟨op,v,capAt k⟩]}

private theorem apart {obj : ObjectId} {old : Cell} (atG : At h g c s)
    (live : h.objects obj = some old) (no : old.generatorSlots = none) : obj ≠ g := by
  rintro rfl
  rw [atG.live] at live
  cases live
  rw [atG.slots] at no
  contradiction

/-- In either busy state a real invocation allocates an independent
capability with *both* resolving functions still available, appends it
after the complete previous queue, and schedules no additional jobs.
No premise assumes the effect of the capability constructor. -/
theorem reentry (atG : At h g c s) (async : s.asynchronous = true)
    (brand : s.brand = none) (state : active s.state)
    (promises : PromiseAudit.Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (op : GeneratorMethod) (v : Value) :
    let after := reentered r h g c s op v k j
    let cap := capAt k
    Runs (ecmaDispatch initial opts) h (asyncGeneratorMethod r op (.object g) v)
      after (.ok (.object cap.promise)) ∧
    after.objects cap.promise = some (PromiseAudit.initial r.promiseProto) ∧
    Pair r after ⟨j+1⟩ cap.resolve cap.reject ∧ Available after ⟨j+1⟩ cap.promise ∧
    after.promiseJobs = h.promiseJobs ∧
    At after g {c with generatorSlots := some {s with queue := s.queue ++ [⟨op,v,cap⟩]}}
      {s with queue := s.queue ++ [⟨op,v,cap⟩]} := by
  intro after cap
  obtain ⟨made,ext,pending,pair,available,_,_,jobs⟩ :=
    factory (caller := initial) (opts := opts) promises clear free
  have during : At (finish r h k j) g c s := ⟨ext.1 _ _ atG.live,atG.slots⟩
  have ne := apart during pending rfl
  have l : cap.resolve ≠ g := by
    have no : h.objects cap.resolve = none := clear _ (by simp [cap,capAt])
    rintro eq; rw [eq,atG.live] at no; contradiction
  have n : cap.reject ≠ g := by
    have no : h.objects cap.reject = none := clear _ (by simp [cap,capAt])
    rintro eq; rw [eq,atG.live] at no; contradiction
  refine ⟨busy_after_creation during async brand state made,
    (Heap.get_other _ _ _ _ ne).trans pending,?_,available,jobs,stored ..⟩
  obtain ⟨_,yes,yesRest⟩ := pair.resolve.live
  obtain ⟨_,no,noRest⟩ := pair.reject.live
  exact ⟨⟨_,(Heap.get_other _ _ _ _ l).trans yes,yesRest⟩,
    ⟨_,(Heap.get_other _ _ _ _ n).trans no,noRest⟩⟩

/-- Throw and a synchronously failing return converge to the same
rejection, with a consumed resolving pair and a host notification. -/
theorem reentry_rejects (atG : At h g c s) (async : s.asynchronous = true)
    (brand : s.brand = none) (state : s.state = .drainingQueue) (emptyQ : s.queue = [])
    (promises : PromiseAudit.Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (op : GeneratorMethod) (input reason : Value)
    (route : op = .throwValue ∧ input = reason ∨
      op = .returnValue ∧
      let after := reentered r h g c s op input k j
      PromiseAudit.promise (ecmaDispatch initial opts) r r.promiseConstructor input after after
        (.error (.thrown reason))) :
    let after := reentered r h g c s op input k j
    let cap := capAt k
    let d := ecmaDispatch initial opts
    Runs d h (asyncGeneratorMethod r op (.object g) input)
      after (.ok (.object cap.promise)) ∧
    ∃ last, Runs d after (asyncGeneratorDrainQueue r g) last (.ok ()) ∧
      last.objects cap.promise = some (PromiseAudit.States.plain r (.rejected reason)) ∧
      Spent last ⟨j+1⟩ ∧ last.rejectionEvents = after.rejectionEvents ++ [(cap.promise,false)] ∧
      last.promiseJobs = h.promiseJobs ∧ ∃ lastCell, At last g lastCell {s with state := .completed} := by
  intro after cap d
  obtain ⟨called,present,pair,valid,jobs,queued⟩ := reentry (initial := initial) (opts := opts)
    atG async brand (.inl state) promises clear free op input
  let record := GeneratorRequest.mk op input cap
  let slot := {s with queue := s.queue ++ [record]}
  let cell := {c with generatorSlots := some slot}
  let popped := store after g cell {slot with queue := []}
  have head : slot.queue = [record] := by simp [slot,emptyQ]
  have atPop : At popped g {cell with generatorSlots := some {slot with queue := []}}
      {slot with queue := []} := stored ..
  have ne : cap.promise ≠ g := apart queued present rfl
  have nf : cap.reject ≠ g := by
    have no : h.objects cap.reject = none := clear _ (by simp [cap,capAt])
    rintro eq; rw [eq,atG.live] at no; contradiction
  have still : popped.objects cap.promise = some (PromiseAudit.initial r.promiseProto) :=
    (Heap.get_other _ _ _ _ ne).trans present
  have code : PromiseAudit.Code r popped cap.reject (.promiseClosure (.resolve ⟨j+1⟩ true)) := by
    obtain ⟨_,no,rest⟩ := pair.reject.live
    exact ⟨_,(Heap.get_other _ _ _ _ nf).trans no,rest⟩
  let sent := delivered r popped cap.promise ⟨j+1⟩ true reason
  have rejection : Runs d popped (call (.object cap.reject) .undefined [reason]) sent
      (.ok .undefined) := send code still valid (by intro impossible; contradiction)
  have ok : settle d r cap (.error reason) true popped sent (.ok ()) := by
    change run d _ _ _ _ at rejection
    rw [run_call] at rejection
    exact .inl ⟨_,_,rejection,rfl,rfl⟩
  obtain ⟨rejected,spent,keep,_,_,_⟩ :=
    PromiseAudit.States.delivered_at r popped cap.promise ⟨j+1⟩ true reason
  have done : At sent g _ {slot with queue := []} :=
    ⟨(keep _ ne.symm).trans atPop.live,rfl⟩
  let doneCell := {cell with generatorSlots := some {slot with queue := []}}
  let last := store sent g doneCell {s with state := .completed}
  refine ⟨called,last,?_,(Heap.get_other _ _ _ _ ne).trans rejected,spent,rfl,jobs,_,stored ..⟩
  have rest : Flow d r g sent .drain last (.ok ()) := by
    apply (empty done state rfl).mpr
    simp [last,slot,emptyQ,doneCell]
  rw [drain_iff]
  rcases route with ⟨rfl,rfl⟩|⟨rfl,failed⟩
  · apply (immediate queued state head Immediate.throwValue).mpr
    exact .inl ⟨sent,(),ok,rest⟩
  · apply (return_head queued state head).mpr
    apply (await_cases queued state head).mpr
    exact .inr ⟨after,.thrown reason,failed, .inl ⟨after,reason,Runs.done,
      .inl ⟨sent,(),⟨_,_,_,_,queued,head,ok⟩,rest⟩⟩⟩

/-- If the only reentrant request is throw, its freshly created
capability actually rejects, including host rejection tracking. -/
theorem reentry_throw (atG : At h g c s) (async : s.asynchronous = true)
    (brand : s.brand = none) (state : s.state = .drainingQueue) (emptyQ : s.queue = [])
    (promises : PromiseAudit.Installed r h i) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (reason : Value) :
    let after := reentered r h g c s .throwValue reason k j
    let cap := capAt k
    let d := ecmaDispatch initial opts
    Runs d h (asyncGeneratorMethod r .throwValue (.object g) reason)
      after (.ok (.object cap.promise)) ∧
    ∃ last, Runs d after (asyncGeneratorDrainQueue r g) last (.ok ()) ∧
      last.objects cap.promise = some (PromiseAudit.States.plain r (.rejected reason)) ∧
      Spent last ⟨j+1⟩ ∧ last.rejectionEvents = after.rejectionEvents ++ [(cap.promise,false)] ∧
      last.promiseJobs = h.promiseJobs ∧ ∃ lastCell, At last g lastCell {s with state := .completed} := by
  exact reentry_rejects atG async brand state emptyQ promises clear free
    .throwValue reason reason (.inl ⟨rfl,rfl⟩)

end Ecma262.Runtime.AsyncGeneratorAudit
