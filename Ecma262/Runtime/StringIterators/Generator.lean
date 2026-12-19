module

public import Ecma262.Runtime.StringIterators.Traversal
public import Ecma262.Runtime.ContainerIterators.Errors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringIterators
open ClosureIterators ContainerIterators
open StandardConstructors.Generic (pushed)
open Enumeration (publish)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def cell (r : Realm) (state : GeneratorState) : Cell :=
  {base := Ordinary.create (some r.stringIteratorProto),
   generatorSlots := some {asynchronous := false,brand := some (brand .string),state}}

def frame (r : Realm) (s : JSString) (g : ObjectId) : GeneratorFrame :=
  ⟨{realm := r,generator := some g},fun _ => Program.repeatFrom 0 (ClosureIterators.stringBody r s)⟩

def created (r : Realm) (s : JSString) (h : Heap) (g : ObjectId) :=
  (h.set g (cell r .suspendedStart)).storeFrame g (some (frame r s g))

structure Active (r : Realm) (s : JSString) (h : Heap) (g : ObjectId) (i : Nat) : Prop where
  live : h.objects g = some (cell r (Mode.status i))
  saved : ∃ fr, h.generators g = some fr ∧
    fr.resume (.ok .undefined) = Program.repeatFrom i (ClosureIterators.stringBody r s)

structure Finished (r : Realm) (h : Heap) (g : ObjectId) : Prop where
  live : h.objects g = some (cell r .completed)
  released : h.generators g = none

variable {h mid f : Heap} {g fn id : ObjectId} {s a : JSString} {i j : Nat}
  {r caller owner : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value}

private theorem invoke (method : Installed h fn r .stringIter) (args : List Value)
    {out : Outcome Value} (run : Runs (ecmaDispatch caller opts host policy)
      (pushed r h fn) (exposeThrow r (stringIter r recv)) f out) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args)
      {f with contexts := h.contexts} out := by
  obtain ⟨m,live,owner,code,yes⟩ := method.live
  let ctx : ExecutionContext := {realm := r,function := some fn}
  refine .step (.read live) ?_
  simp only [Program.bind,yes,ite_true]
  refine .step (.invoke live (body := withContext ctx (exposeThrow r
    (builtinCall r fn .stringIter recv args opts))) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,code,builtinBody,owner,ctx]
  · exact withContext_restores _ h _ ctx _ _ run

/-- Any effects of ToString occur before allocation. The frame retains
the converted String rather than the receiver object. -/
theorem creation (method : Installed h fn r .stringIter)
    (convert : Runs (ecmaDispatch caller opts host policy) (pushed r h fn)
      (StringFn.coerce r recv) (pushed r mid fn) (.ok s))
    (free : mid.objects g = none) (clean : mid.generators g = none) (args : List Value) :
    let next := created r s {mid with contexts := h.contexts} g
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) next (.ok (.object g)) ∧
      Active r s next g 0 := by
  intro next
  refine ⟨invoke (f := created r s (pushed r mid fn) g) method args ?_,
    mid.get_set _ _,⟨frame r s g,?_,rfl⟩⟩
  · apply Runs.expose_normal
    unfold stringIter
    apply Runs.bind_normal convert
    exact .step (.alloc free) (.step .contexts (.step .resolve (.step .contexts
      (.step .replaceContexts (.step .contexts (.step .replaceContexts
        (.saveGenerator clean (.step .replaceContexts .done))))))))
  · simp [next,created,Heap.storeFrame]

theorem create (method : Installed h fn r .stringIter) (s : JSString)
    (free : h.objects g = none) (clean : h.generators g = none) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) (.string s) args)
      (created r s h g) (.ok (.object g)) ∧ Active r s (created r s h g) g 0 :=
  creation (mid := h) method .done free clean args

theorem abrupt (method : Installed h fn r .stringIter) {e : Value}
    (bad : Runs (ecmaDispatch caller opts host policy) (pushed r h fn)
      (StringFn.coerce r recv) f (.error (.thrown e))) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args)
      {f with contexts := h.contexts} (.error (.thrown e)) := by
  apply invoke method
  apply Runs.expose_thrown
  unfold stringIter
  exact Runs.bind_abrupt bad

theorem bad_receiver (method : Installed h fn r .stringIter)
    (bad : recv = .undefined ∨ recv = .null ∨ ∃ v, recv = .symbol v)
    (free : h.objects id = none) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args)
      (raised r h id) (.error (.thrown (.object id))) := by
  apply mismatch method free
  rcases bad with rfl|rfl|⟨v,rfl⟩ <;> exact .done

def running (r : Realm) (h : Heap) (g : ObjectId) := h.set g (cell r .executing)

def closed (r : Realm) (h : Heap) (g : ObjectId) :=
  ((running r h g).storeFrame g none).set g (cell r .completed)

theorem beginNext (active : Active r s h g i) (args : List Value) {d : Dispatch} {answer : Value}
    (work : Runs d (running r (pushed owner h fn) g)
      (Program.bind (Program.issue (.driveGenerator g (.ok .undefined))) (fun event =>
        match event with
        | .paused (.yielding v) => do setGeneratorState g .suspendedYield; return v
        | .paused (.awaitAt _) => required none
        | .finish completion => do
          setGeneratorState g .completed
          finishedGenerator owner completion)) f (.ok answer)) :
    Runs d (pushed owner h fn) (builtinCall owner fn .stringNext (.object g) args opts)
      f (.ok answer) := by
  have seen : (pushed owner h fn).objects g = some (cell r (Mode.status i)) := active.live
  refine .step (.read seen) ?_
  cases i <;> simp only [Program.bind,cell,Mode.status,ite_true,Nat.succ_ne_zero,ite_false,
    bne_self_eq_false,Bool.false_or] <;>
    exact .step (.read seen) (.step .resolve (.step (.write seen) work))

theorem suspend (caller : Realm) (opts : ScriptSyntax.Options) (host : Host) (policy : Option Sort.Policy)
    (r : Realm) (hit : stringStep s i = some (a.val,j)) (free : h.objects id = none) :
    Suspends (ecmaDispatch caller opts host policy) h (Program.repeatFrom i (ClosureIterators.stringBody r s))
      (publish r h id (.string a) false)
      (.yielding (.object id)) (afterYield (ClosureIterators.stringBody r s) j) := by
  refine .inLoop (resume := continueAt j) ?_
  unfold ClosureIterators.stringBody
  rw [hit]
  have text : Runs (ecmaDispatch caller opts host policy) h (buildString a.val) h (.ok a) :=
    .step (.string a.property) .done
  apply SimpleAudit.before text
  unfold emit
  exact SimpleAudit.before (ContainerIterators.result caller opts host policy free r _ false) .yielded

end Ecma262.Runtime.StringIterators
