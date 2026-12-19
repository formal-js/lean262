import Checks.TailForwardingRealm
import Ecma262.Runtime.Tail.Resources.ForwardingDepth

namespace Checks.TailForwarding
open Ecma262 Runtime Runtime.Tail.Resources Runtime.Tail.Resources.Forwarding
open Runtime.RealmLayout Runtime.RealmStages Checks.RealmLayout
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def chain (a : Site) (n : Nat) := a :: List.replicate n a

/-- The compact alternative changes how the target of the public
property lookup is invoked. The same object supplies the same receiver
and actual arguments to the loop. -/
def invoke (compact : Bool) (a : Site) (n : Nat) (x : Effects.Target) : Program Value := do
  let entry ← get a.realm.functionProto (FunctionPrototype.Op.call.key a.realm)
  let y := around x (List.replicate n a)
  if compact then
    let selected ← Effects.Request.select ⟨entry,.object y.fn,y.recv :: y.args⟩
    Forwarding.run .bounded selected
  else call entry (.object y.fn) (y.recv :: y.args)

theorem through {r : Realm} {h f : Heap} {x : Effects.Target} {out : Outcome Value}
    {a : Site} {n : Nat} (link : Public a h)
    (execution : Routed (stageDispatch r) h (chain a n) x f out) (compact : Bool) :
    Runs (stageDispatch r) h (invoke compact a n x) f out := by
  cases compact with
  | false => exact link.runs execution
  | true =>
    let y := around x (List.replicate n a)
    have lookup := FunctionPrototype.lookup (initial := r) (opts := {})
      (host := {agentSignifier := r.agentSignifier}) (policy := some StableSort.policy)
      link.installed link.method
    have response : Runs (stageDispatch r) h
        (Effects.Request.select ⟨.object a.fn,.object y.fn,y.recv :: y.args⟩)
        h (.ok (y.via a.fn)) := by
      obtain ⟨c,seen,_,_,yes,_⟩ := link.method.2.live
      simp only [Effects.Request.select,Bind.bind,CollectionKeys.Methods.read_at seen,yes,ite_true]
      exact .done
    exact ((lookup _ _).mpr ⟨rfl,rfl⟩).bind_normal (response.bind_normal execution.bounded)

def launch (compact : Bool) (a : Site) (n m : Nat) (first second : ObjectId) (args : List Value)
    (x y : Value) : Program Value := do
  initializeHostDefinedRealm a.realm {legacyBuiltins := {},sharedAccess := .concurrent}
  let ctx ← currentContext
  let g ← createIteratorFromClosure (GeneratorAudit.echo ctx.realm x) none
    (a.realm.generatorProto false)
  let _ ← invoke compact a n (method first g args)
  invoke compact a m (method second g [y])

theorem member {a : Site} {h : Heap} (link : Public a h) (n : Nat) :
    ∀ b ∈ chain a n, b.live h := by
  intro b mem
  rcases List.mem_cons.mp mem with rfl|more
  · exact link.method.2
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp more
    exact link.method.2

/-- Real initialized realm, both optional-feature modes, arbitrary
nonempty chains before the first yield and the later resumption. A
throw must propagate its exact value and must not allocate the final
iterator result. Both executions preserve the earlier yielded object. -/
theorem from_empty (policies : Policies) (n m : Nat) (op : GeneratorMethod)
    (args : List Value) (x y : Value) :
    let r := realm policies
    ∃ a b o ctx first second g id last made mid final out,
      Bootstrapped r empty {} .concurrent a b ∧
      Public ⟨r,o⟩ b.heap ∧ b.heap.contexts = [ctx] ∧
      GeneratorAudit.link r b.heap .next first ∧ GeneratorAudit.link r b.heap op second ∧
      (∀ compact, Runs (stageDispatch r) empty (launch compact ⟨r,o⟩ n m first second args x y)
        final out) ∧
      Runs (stageDispatch r) b.heap (createIteratorFromClosure (GeneratorAudit.echo ctx.realm x)
        none (r.generatorProto false)) made (.ok g) ∧
      (∀ compact, Runs (stageDispatch r) made (invoke compact ⟨r,o⟩ n (method first g args))
        mid (.ok (.object id))) ∧
      (∀ compact, Runs (stageDispatch r) mid (invoke compact ⟨r,o⟩ m (method second g [y]))
        final out) ∧
      GeneratorAudit.parked mid g (r.generatorProto false) ctx.realm ∧
      GeneratorAudit.exhausted final g (r.generatorProto false) ∧
      mid.objects id = some (Enumeration.hasDone ctx.realm x false) ∧
      final.objects id = some (Enumeration.hasDone ctx.realm x false) ∧
      GeneratorAudit.terminalResult r op y last final out ∧ final.contexts = [ctx] := by
  intro r
  obtain ⟨a,b,k,o,ctx,boot,stack,link,layout,room⟩ := available policies
  have top : b.heap.contexts.head? = some ctx := by rw [stack];rfl
  obtain ⟨_,unused,vacant⟩ := room k (by omega)
  have firstFree := (room (k+1) (by omega)).2.1
  have secondFree := (room (k+2) (by omega)).2.1
  obtain ⟨first,second,made,mid,final,out,next,methodCode,create,early,retained,
    one,two,_,back,paused,closed,seen,kept,result⟩ :=
    journey (start := r) (opts := {}) (host := {agentSignifier := r.agentSignifier})
      (policy := some StableSort.policy) layout (member link n) (member link m)
      top unused vacant firstFree secondFree (by simp) (by simp) (by simp)
      op args x y (r.generatorProto false)
  refine ⟨a,b,o,ctx,first,second,_,_,_,made,mid,final,out,boot,link,stack,next,methodCode,
    ?_,create,through (link.retained early) one,through (link.retained retained) two,
    paused,closed,seen,kept,result,back.trans stack⟩
  intro compact
  exact boot.run.bind_normal (EnvironmentRecords.context_iff.mpr ⟨ctx,top,
    create.bind_normal ((through (link.retained early) one compact).bind_normal
      (through (link.retained retained) two compact))⟩)

end Checks.TailForwarding
