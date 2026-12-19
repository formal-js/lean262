module

public import Ecma262.Runtime.AsyncGeneratorAudit.Concrete
public import Ecma262.Runtime.PromiseHandlers.Continue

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

open HostLayer.Rejections (marked)
open PromiseAudit (Code)
variable {p yes no : ObjectId} {i : Nat}

def listening (r : Realm) (yes no : ObjectId) :=
  marked (PromiseAudit.initial r.promiseProto) (.pending [] []) none
    (some ⟨yes,none⟩) (some ⟨no,none⟩)

def registered (r : Realm) (h : Heap) (g p yes no : ObjectId) :=
  (both h r g yes no).set p (listening r yes no)

theorem both_preserve (freeY : h.objects yes = none) (freeN : h.objects no = none)
    {obj : ObjectId} {old : Cell} (live : h.objects obj = some old) :
    (both h r g yes no).objects obj = some old := by
  have ny : obj ≠ yes := by rintro rfl; rw [live] at freeY; contradiction
  have nn : obj ≠ no := by rintro rfl; rw [live] at freeN; contradiction
  exact (elsewhere _ _ _ _ _ _ nn).trans ((elsewhere _ _ _ _ _ _ ny).trans live)

open HostLayer.Fields (posted)
open HostLayer.Rejections (event)
open PromiseAudit.States (plain jobOwner)

def scheduled (h : Heap) (r : Realm) (p yes no : ObjectId) : PromiseState → Heap
  | .pending .. => h
  | .fulfilled x => posted h (.reaction ⟨none,false,some ⟨yes,none⟩⟩ x) (some r)
  | .rejected x => posted (event h p .handle) (.reaction ⟨none,true,some ⟨no,none⟩⟩ x) (some r)

def onPromise (r : Realm) (h : Heap) (g p yes no : ObjectId) (status : PromiseState) :=
  (scheduled (both h r g yes no) r p yes no status).set p
    (marked (plain r status) status none (some ⟨yes,none⟩) (some ⟨no,none⟩))

/-- Both fresh handlers are retained. Pending promises record both
reactions, whereas a settled promise schedules only the winning side.
A first handler on a rejected promise also reports the handle event. -/
theorem await_promise {status : PromiseState} (atG : At h g c s) (state : s.state = .drainingQueue)
    (head : s.queue = ⟨.returnValue,.object p,cap⟩ :: q)
    (installed : PromiseAudit.Installed r h i)
    (pending : h.objects p = some (plain r status))
    (freeY : h.objects yes = none) (freeN : h.objects no = none) (ne : yes ≠ no) :
    let after := onPromise r h g p yes no status
    Runs (ecmaDispatch initial opts) h (asyncGeneratorDrainQueue r g) after (.ok ()) ∧
    At after g c s ∧ after.objects p = some
      (marked (plain r status) status none (some ⟨yes,none⟩) (some ⟨no,none⟩)) ∧
    Code r after yes (.generatorAwaitReturn g false) ∧
    Code r after no (.generatorAwaitReturn g true) := by
  intro after
  let built := both h r g yes no
  have found : built.objects p = some (plain r status) :=
    both_preserve freeY freeN pending
  have cy : built.objects yes = some (handler r g false) :=
    (elsewhere _ _ _ _ _ _ ne).trans (attached ..)
  have cn : built.objects no = some (handler r g true) := attached ..
  have y : Code r built yes (.generatorAwaitReturn g false) := ⟨_,cy,rfl,rfl,rfl⟩
  have n : Code r built no (.generatorAwaitReturn g true) := ⟨_,cn,rfl,rfl,rfl⟩
  have yp : yes ≠ p := by rintro rfl; rw [pending] at freeY; contradiction
  have np : no ≠ p := by rintro rfl; rw [pending] at freeN; contradiction
  have gp : g ≠ p := by
    rintro rfl
    have same := Option.some.inj (atG.live.symm.trans pending)
    subst c
    cases atG.slots
  have resolve : PromiseAudit.promise (ecmaDispatch initial opts) r r.promiseConstructor
      (.object p) h h (.ok p) := by
    rw [← PromiseAudit.run_promise]
    exact PromiseHandlers.identity_resolve (s := status) installed pending
  have same {obj : ObjectId} (off : obj ≠ p) : after.objects obj = built.objects obj := by
    unfold after onPromise
    rw [Heap.get_other _ _ _ _ off]
    cases status <;> rfl
  refine ⟨?_,⟨(same gp).trans (both_preserve freeY freeN atG.live),
    atG.slots⟩,Heap.get_set ..,⟨_,(same yp).trans cy,rfl,rfl,rfl⟩,
    ⟨_,(same np).trans cn,rfl,rfl,rfl⟩⟩
  rw [drain_iff,return_head atG state head,await_cases atG state head]
  refine .inl ⟨_,_,resolve,⟨_,_,freeY,freeN,ne,?_,rfl⟩,rfl⟩
  refine ⟨_,_,_,_,_,_,PromiseAudit.States.callback y,PromiseAudit.States.callback n,
    found,rfl,scheduled built r p yes no status,?_,rfl,rfl⟩
  cases status with
  | pending => rfl
  | fulfilled => exact HostLayer.Fields.reaction (jobOwner cy rfl)
  | rejected =>
    have keep : (event built p .handle).objects no = some (handler r g true) := cn
    exact HostLayer.Fields.reaction (jobOwner keep rfl)

/-- A pending intrinsic promise is used directly. Both callback
identities survive registration, the queue including the returning
head is unchanged, and no reaction job is run or scheduled yet. -/
theorem pending_return (atG : At h g c s) (state : s.state = .drainingQueue)
    (head : s.queue = ⟨.returnValue,.object p,cap⟩ :: q)
    (installed : PromiseAudit.Installed r h i)
    (pending : h.objects p = some (PromiseAudit.initial r.promiseProto))
    (freeY : h.objects yes = none) (freeN : h.objects no = none) (ne : yes ≠ no) :
    let after := registered r h g p yes no
    Runs (ecmaDispatch initial opts) h (asyncGeneratorDrainQueue r g) after (.ok ()) ∧
    At after g c s ∧ after.objects p = some (listening r yes no) ∧
    Code r after yes (.generatorAwaitReturn g false) ∧
    Code r after no (.generatorAwaitReturn g true) ∧ after.promiseJobs = h.promiseJobs ∧
    after.rejectionEvents = h.rejectionEvents := by
  obtain ⟨run,preserved,found,cy,cn⟩ :=
    await_promise (initial := initial) (opts := opts) (status := .pending [] [])
      atG state head installed pending freeY freeN ne
  exact ⟨run,preserved,found,cy,cn,rfl,rfl⟩

end Ecma262.Runtime.AsyncGeneratorAudit
