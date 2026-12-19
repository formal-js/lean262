module

public import Ecma262.Runtime.ModuleExamples.Cycle
public import Ecma262.Runtime.ModuleExamples.History

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleExamples
open Runner

def Example.host (x : Example) (r : Realm) := Runner.Modules.host r x.units
def Example.dispatch (x : Example) (r : Realm) := Runner.dispatch r (x.host r)

def Example.setup (x : Example) (r : Realm) : Program Unit := do
  initializeHostDefinedRealm r
  Runner.Modules.register r x.units

def beginEvaluation (r : Realm) : Program ObjectId := do
  let promise ← evaluateModule r a
  Program.issue (.replaceContexts [])
  return promise

/-- Reusing B also observes the rejection of its cycle root in the
asynchronous failure example, even though B itself succeeded. -/
def reuse (r : Realm) : Program (ObjectId × ObjectId) := do
  Program.issue (.replaceContexts [{realm := r}])
  let pa ← evaluateModule r a
  let pb ← evaluateModule r b
  return (pa,pb)

structure Loaded (x : Example) (r : Realm) (g : Graph) (h : Heap) : Prop where
  figure : x.graph = some g
  preparation : ∃ before promise,
    Runs (x.dispatch r) empty (x.setup r) before (.ok ()) ∧
    rows before x.units.length = some (initial x.units.length .new) ∧
    Runs (x.dispatch r) before (loadRequestedModules r a) h (.ok promise) ∧
    settlement h promise = some (.fulfilled .undefined)
  resolved : edges h x.units.length = some g.edges
  status : rows h x.units.length = some (initial x.units.length .unlinked)

/-- Every path starts at the empty heap and uses the parsed source units.
The evaluation path checks both initial and repeated Evaluate calls. -/
inductive Trace (x : Example) (r : Realm) : Prop where
  | missing (figure : x.graph = none)
      (started : Runs (x.dispatch r) empty (x.setup r) before (.ok ()))
      (fresh : rows before x.units.length = some (initial x.units.length .new))
      (loaded : Runs (x.dispatch r) before (loadRequestedModules r a) h (.ok p))
      (rejection : settlement h p = some (.rejected reason))
      (unchanged : rows h x.units.length = some (initial x.units.length .new))
  | syntaxError (bad : x.linkError = true) (loaded : Loaded x r g h)
      (failed : Runs (x.dispatch r) h (linkModule a) last (.error (.fault .syntaxError)))
      (rollback : rows last x.units.length = some (g.afterLink true))
      (retry : Runs (x.dispatch r) last (linkModule a) again (.error (.fault .syntaxError)))
      (same : rows again x.units.length = some (g.afterLink true))
  | evaluated (good : x.linkError = false) (loaded : Loaded x r g h)
      (link : Runs (x.dispatch r) h (linkModule a) linked (.ok ()))
      (linkedState : rows linked x.units.length = some (g.afterLink false))
      (evaluation : Runs (x.dispatch r) linked (beginEvaluation r) evaluating (.ok p))
      (jobs : History (x.dispatch r) r p x.units.length evaluating x.stages last)
      (again : Runs (x.dispatch r) last (reuse r) final (.ok (p,pb)))
      (original : settlement final p = some state)
      (same : settlement final pb = some state)
      (expected : x.stages.getLast?.map Snapshot.state = some state)
      (noReplay : rows final x.units.length = rows last x.units.length)

structure Certificate (P : Prop) : Type 1 where
  down : P

private def verify (P : Prop) [Decidable P] (err : String) : Except String (Certificate P) :=
  if h : P then .ok ⟨h⟩ else .error err

private structure Normal (δ : Dispatch) (h : Heap) (p : Program α) where
  heap : Heap
  result : α
  next : Supply
  proof : Runs δ h p heap (.ok result)

private def expect {δ : Dispatch} {h : Heap} {p : Program α}
    (search : Search (Runs δ h p)) (err : String) : Except String (Normal δ h p) := do
  let ⟨heap,out,s,proof⟩ ← search
  match out,proof with
  | .ok result,ok => return ⟨heap,result,s,ok⟩
  | .error _,_ => throw err

private def badLink {δ : Dispatch} {h : Heap} (search : Search (Runs δ h (linkModule a))) :
    Except String {x : Heap × Supply //
      Runs δ h (linkModule a) x.1 (.error (.fault .syntaxError))} := do
  let ⟨heap,out,s,proof⟩ ← search
  match out,proof with
  | .error (.fault .syntaxError),ok => return ⟨(heap,s),ok⟩
  | _,_ => throw "expected SyntaxError during linking"

/-- A successful search carries proofs of all field values at each
checkpoint. Syntax failure, incomplete search and disagreement with a
table are distinct from an abrupt ECMAScript completion. -/
def check (r : Realm) (x : Example) (parseBudget fuel jobLimit : Nat) :
    Except String (Certificate (Trace x r)) := do
  let δ := x.dispatch r
  let frames : Frames δ := Runner.frames r (x.host r)
  let init := withReader (startRealm r (x.host r) fuel) (chartReader parseBudget)
  let start : Normal δ empty (x.setup r) ← expect (follow init fuel (fun _ => Runner.Modules.register r x.units) frames)
    "unexpected exception during module registration"
  have prepared : Runs δ empty (x.setup r) start.heap (.ok ()) := start.proof
  let n := x.units.length
  let fresh ← verify (rows start.heap n = some (initial n .new)) "initial state"
  let load ← expect (evaluateWith δ frames fuel start.next start.heap (loadRequestedModules r a))
    "LoadRequestedModules did not return a promise"
  let h := load.heap
  match figure : x.graph with
  | none =>
    match outcome : settlement h load.result with
    | some (.rejected reason) =>
      let same ← verify (rows h n = some (initial n .new)) "changed after failed loading"
      return ⟨.missing figure prepared fresh.down load.proof outcome same.down⟩
    | _ => throw "expected missing dependency"
  | some g =>
    let settled ← verify (settlement h load.result = some (.fulfilled .undefined))
      "loading promise did not resolve to undefined"
    let dependencies ← verify (edges h n = some g.edges) "resolved edges differ"
    let unlinked ← verify (rows h n = some (initial n .unlinked)) "state after loading"
    have loaded : Loaded x r g h :=
      ⟨figure,⟨_,_,prepared,fresh.down,load.proof,settled.down⟩,dependencies.down,unlinked.down⟩
    let link := evaluateWith δ frames fuel load.next h (linkModule a)
    match kind : x.linkError with
    | true =>
      let ⟨(last,supply),failed⟩ ← badLink link
      let rolledBack ← verify (rows last n = some (g.afterLink true)) "incorrect rollback"
      let ⟨(again,_),retried⟩ ← badLink (evaluateWith δ frames fuel supply last (linkModule a))
      let same ← verify (rows again n = some (g.afterLink true)) "incorrect rollback on retry"
      return ⟨.syntaxError kind loaded failed rolledBack.down retried same.down⟩
    | false =>
      let linked ← expect link "unexpected linking error"
      let ready ← verify (rows linked.heap n = some (g.afterLink false)) "linked state"
      let started ← expect (evaluateWith δ frames fuel linked.next linked.heap (beginEvaluation r))
        "Evaluate did not return a promise"
      let p := started.result
      let jobs ← runJobs δ frames r p n fuel jobLimit started.next started.heap
      let stages ← verify (jobs.states = x.stages) "job snapshots differ"
      let reused ← expect (evaluateWith δ frames fuel jobs.supply jobs.last (reuse r))
        "Evaluate of already evaluated modules failed"
      let sameId ← verify (reused.result.1 = p) "changed A's top-level promise"
      let final := reused.heap
      match state : settlement final p with
      | none => throw "missing A promise"
      | some result =>
        let same ← verify (settlement final reused.result.2 = some result) "incorrect B promise"
        let expected ← verify (x.stages.getLast?.map Snapshot.state = some result)
          "unexpected settlement"
        let noReplay ← verify (rows final n = rows jobs.last n) "changed fields after reuse"
        have again : Runs δ jobs.last (reuse r) final (.ok (p,reused.result.2)) := by
          exact Eq.mp (congrArg (fun v => Runs δ jobs.last (reuse r) final
            (.ok (v,reused.result.2))) sameId.down) reused.proof
        return ⟨.evaluated kind loaded linked.proof ready.down started.proof
          (stages.down ▸ jobs.proof) again state same.down expected.down noReplay.down⟩

def all : List Example :=
  [.chain,.badImport,.throwB,.missing,.cycle,.badCycleImport,.throwA,.asynchronous,.rejectC]

theorem exhaustive (x : Example) : x ∈ all := by cases x <;> decide

def checkCases (r : Realm) (parseBudget fuel jobLimit : Nat) :
    (xs : List Example) → Except String (Certificate (∀ x ∈ xs, Trace x r))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let first ← (check r x parseBudget fuel jobLimit).mapError
      (fun reason => s!"{repr x} — {reason}")
    let rest ← checkCases r parseBudget fuel jobLimit xs
    return ⟨List.forall_mem_cons.mpr ⟨first.down,rest.down⟩⟩

def checkAll (r : Realm) (parseBudget fuel jobLimit : Nat) :
    Except String (Certificate (∀ x, Trace x r)) := do
  let done ← checkCases r parseBudget fuel jobLimit all
  return ⟨fun x => done.down x (exhaustive x)⟩

end Ecma262.Runtime.ModuleExamples
