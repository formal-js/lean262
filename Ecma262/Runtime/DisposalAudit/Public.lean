module

public import Ecma262.Runtime.DisposalAudit.Timing

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DisposalAudit
open StackConstructors StackConstructors.Async
open WeakConstructors (Entry enter wrap)
open Interfaces (prepareAwait)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r caller : Realm} {δ : Dispatch} {h mid captured : Heap} {o dst fn : ObjectId}
  {c : Cell} {s : DisposableSlots} {mode : Bool} {v : Value} {args : List Value}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {index n : Nat} {waiting ctx : ExecutionContext} {cap : PromiseCapability}

private theorem proto_other (installed : Record r h mode)
    (live : h.objects o = some c) (brand : c.stackSlots mode = some s) :
    r.disposableProto mode ≠ o := by
  obtain ⟨p,found,_,_,_,a,b,_⟩ := installed.ordinary
  intro eq
  rw [eq, live, Option.some.injEq] at found
  subst p
  cases mode
  · cases a.symm.trans brand
  · cases b.symm.trans brand

private theorem method_other (entry : Entry r h fn op name arity ctor)
    (live : h.objects o = some c) (ordinary : c.flavor = .ordinary) : fn ≠ o := by
  obtain ⟨m,found,_,builtin,_⟩ := entry.live
  rintro rfl
  rw [live,Option.some.injEq] at found
  subst m
  rw [ordinary] at builtin
  contradiction

/-- Public lookup and call of move followed by both aliases on the target.
The source stays disposed, while the target has the full original list
in registration order and no user-supplied constructor is consulted. -/
theorem public_move (installed : Record r h mode)
    (live : h.objects o = some c) (plain : Instances.FreshOrdinary c (r.disposableProto mode))
    (typed : c.typedArray = none) (brand : c.stackSlots mode = some s)
    (pending : s.disposed = false) (fresh : h.objects dst = none) (args : List Value) :
    let δ := ecmaDispatch caller opts host policy
    let after := transfer r mode h o dst c s
    (∃ mover, Runs δ h (get o (key "move")) h (.ok (.object mover)) ∧
      Runs δ h (call (.object mover) (.object o) args) after (.ok (.object dst))) ∧
    History.state mode o after = some true ∧
    History.slots mode dst after = some {resources := s.resources} ∧
    ∃ disposer,
      Runs δ after (get dst (.sym (symbol r mode))) after (.ok (.object disposer)) ∧
      Runs δ after (get dst (.str (DisposableMethod.dispose.name mode))) after (.ok (.object disposer)) ∧
      Entry r after disposer (.disposable mode .dispose) (title mode .dispose) 0 false := by
  intro δ after
  have ne : dst ≠ o := by rintro rfl; rw [live] at fresh; contradiction
  obtain ⟨src,tgt,closed,items,pristine⟩ := transfer_shape (h := h) r mode s ne c
  obtain ⟨mover,moveDesc,moveEntry⟩ := installed.methods .move
  obtain ⟨disposer,alias,named,entry⟩ := installed.disposer
  have same {x : ObjectId} (a : x ≠ o) (b : x ≠ dst) : after.objects x = h.objects x :=
    (Heap.get_other _ _ _ _ a).trans (Heap.get_other _ _ _ _ b)
  have proto := same (proto_other installed live brand) (installed.proto_ne fresh)
  have untyped : (movedStack r mode s.resources).typedArray = none := by cases mode <;> rfl
  refine ⟨⟨mover,installed.inherited live plain typed rfl moveDesc .done,?_⟩,?_,?_,
    disposer,installed.inherited tgt pristine untyped proto alias .done,
    installed.inherited tgt pristine untyped proto named .done,
    entry.after (same (method_other entry live plain.1) (entry.fresh_ne fresh))⟩
  · apply invoked moveEntry (recv := .object o) (args := args)
      (final := transfer r mode (enter h r mover) o dst c s)
    simp [action]
    exact (move (h := enter h r mover) live brand pending).mpr ⟨_,fresh,rfl,rfl⟩
  · simp only [History.state,History.slots,after,src,Option.bind,closed]; rfl
  · simp only [History.slots,after,tgt,Option.bind,items]

/-- A transfer in a method getter does not cause the in-progress registration
to write to the empty, closed source. It appends to the transferred list. -/
theorem append_after_move (r : Realm) (mode : Bool) (s : DisposableSlots)
    (ne : dst ≠ o) (c : Cell) (res : DisposableResource) :
    let after := transfer r mode h o dst c s
    let next := push after mode dst (movedStack r mode s.resources) {resources := s.resources} res
    Runs δ after (appendStackResource o mode res) next (.ok ()) ∧
      History.slots mode dst next = some {resources := s.resources ++ [res]} ∧
      History.slots mode o next = some {disposed := true,movedTo := some dst} := by
  intro after next
  obtain ⟨src,tgt,closed,items,_⟩ := transfer_shape (h := h) r mode s ne c
  refine ⟨?_,?_,?_⟩
  · change ReferenceRecords.run δ _ _ _ _
    rw [run_append]
    exact .moved src closed rfl (.here tgt items rfl)
  · simp only [next,push,History.slots,Heap.get_set]
    cases mode <;> rfl
  · simp only [next,push,History.slots,Heap.get_other _ _ _ _ ne.symm,after,src]
    exact closed


def addNull (h : Heap) (mode : Bool) (o : ObjectId) (c : Cell) (s : DisposableSlots) :=
  if mode then push h true o c s marker else h

theorem use_nullish (live : h.objects o = some c) (brand : c.stackSlots mode = some s)
    (pending : s.disposed = false) (owner : s.movedTo = none)
    (test : v = .null ∨ v = .undefined) :
    Runs δ h (disposableMethod r mode .use (.object o) [v]) (addNull h mode o c s) (.ok v) := by
  rw [inspect live,brand]
  simp only [body,pending,Bool.false_eq_true,ite_false]
  cases mode
  · rcases test with rfl | rfl <;> exact .done
  · have append : Runs δ h (appendStackResource o true marker)
        (push h true o c s marker) (.ok ()) := by
      change ReferenceRecords.run δ _ _ _ _
      rw [run_append]
      exact .here live brand owner
    rcases test with rfl | rfl <;> exact Runs.bind_normal append .done

/-- Both stack classes return the original nullish value. Calling the
async class's installed use method adds a real list entry. -/
theorem public_use_nullish (installed : Record r h mode)
    (live : h.objects o = some c) (plain : Instances.FreshOrdinary c (r.disposableProto mode))
    (typed : c.typedArray = none) (brand : c.stackSlots mode = some s)
    (pending : s.disposed = false) (owner : s.movedTo = none)
    (test : v = .null ∨ v = .undefined) :
    let δ := ecmaDispatch caller opts host policy
    let after := addNull h mode o c s
    (∃ use, Runs δ h (get o (key "use")) h (.ok (.object use)) ∧
      Runs δ h (call (.object use) (.object o) [v]) after (.ok v)) ∧
    History.slots mode o after = some (if mode then {s with resources := s.resources ++ [marker]} else s)
      ∧ ∃ disposer,
      Runs δ after (get o (.sym (symbol r mode))) after (.ok (.object disposer)) ∧
      Entry r after disposer (.disposable mode .dispose) (title mode .dispose) 0 false := by
  intro δ after
  obtain ⟨use,useDesc,useEntry⟩ := installed.methods .use
  obtain ⟨disposer,alias,_,entry⟩ := installed.disposer
  refine ⟨⟨use,installed.inherited live plain typed rfl useDesc .done,?_⟩,?_,
    disposer,?_,?_⟩
  · have proof := invoked (initial := caller) (opts := opts) (host := host) (policy := policy)
      useEntry (recv := .object o) (args := [v])
      (final := addNull (enter h r use) mode o c s) (v := v) (by
        simp [action]
        exact use_nullish (h := enter h r use) live brand pending owner test)
    cases mode <;> exact proof
  · cases mode
    · simp only [History.slots,after,addNull,Bool.false_eq_true,ite_false,live]; exact brand
    · exact congrArg (fun x => x.bind (fun c : Cell => c.stackSlots true))
        (Heap.get_set ..)
  · cases mode
    · exact installed.inherited live plain typed rfl alias .done
    · exact installed.inherited (final := after) (Heap.get_set ..) plain typed
        (Heap.get_other _ _ _ _ (proto_other installed live brand)) alias .done
  · cases mode
    · exact entry
    · exact entry.after (Heap.get_other _ _ _ _ (method_other entry live plain.1))

/-- The nil-method case differs from an empty stack. Even with no
callbacks, the public call saves a continuation and returns the promise
before the return completion can trigger settlement. -/
theorem public_await (entry : Entry r h fn (.disposable true .dispose) (title true .dispose) 0 false)
    (capability : Runs (ecmaDispatch caller opts host policy) (enter h r fn)
      (newIntrinsicCapability r) mid (.ok cap))
    (active : mid.contexts.head? = some ctx)
    (found : mid.objects o = some c) (brand : c.stackSlots true = some s)
    (pending : s.disposed = false) (items : s.resources = List.replicate (n+1) marker)
    (ready : Runs (ecmaDispatch caller opts host policy)
      (mark {mid with contexts := ctx :: mid.contexts} true o c s)
      (prepareAwait r .undefined) captured (.ok index))
    (top : captured.contexts = waiting :: mid.contexts)
    (fresh : captured.suspensions index = none) (args : List Value) :
    let k := afterAwait r (fun _ => .done normal)
    let final := Async.save captured h.contexts index waiting cap k
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.object o) args)
      final (.ok (.object cap.promise)) ∧
    final.suspensions index = some ⟨waiting,cap,k⟩ ∧
    final.objects = captured.objects ∧
    ∀ result, k (.ok result) = .done (.returnValue .undefined) := by
  intro k final
  refine ⟨?_,ite_eq_left rfl,rfl,fun _ => rfl⟩
  apply invoked entry (op := .dispose) (mode := true) (recv := .object o) (args := args)
    (final := Async.save captured mid.contexts index waiting cap k)
  apply start capability active
  refine .wait ?_ top fresh
  rw [History.task_entry]
  have began : Runs (ecmaDispatch caller opts host policy) {mid with contexts := ctx :: mid.contexts}
      (History.beginDispose true o) (mark {mid with contexts := ctx :: mid.contexts} true o c s)
        (.ok (some s.resources)) := by
    apply (History.begin_iff (h := {mid with contexts := ctx :: mid.contexts}) found brand).mpr
    rw [pending,ite_eq_right (by decide)]
    exact ⟨rfl,rfl⟩
  apply SimpleAudit.before began.capture
  rw [items]
  exact markers_suspend (pending := normal) ready

end Ecma262.Runtime.DisposalAudit
