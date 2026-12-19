module

public import Ecma262.Runtime.Tail.Resources.MixedExact

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open InvariantAudit.Callable (context)
open Lexical (atStack target Fresh Arrow)
open Effects (released Request)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {h f : Heap} {opts : ScriptSyntax.Options} {initial r : Realm}
  {host : Host} {policy : Option Sort.Policy} {fn arrow it : ObjectId} {id inner : EnvId}
  {recv : Value} {s : FunctionSlots} {t : OrdinaryFunctionSyntax} {ctx : ExecutionContext}
  {out : Outcome Value} {a : Arrow opts} {δ : Dispatch}
local notation "machine" => ecmaDispatch initial opts host policy

theorem Captured.dropped (b : Captured h fn a recv) : Captured (atStack h []) fn a recv :=
  ⟨b.active,b.returns,b.outer⟩

theorem no_suspended (a : Arrow opts) (h : Heap) (fn it : ObjectId) (inner : EnvId) :
    atStack (a.ready (atStack h []) fn inner it) [] =
    atStack (a.ready h fn inner it) [] := by
  simp only [atStack,Arrow.ready,CallableAudit.afterSetup,CallableAudit.frame,
    InvariantAudit.Callable.push,Heap.storeFrame,Heap.set,EnvironmentRecords.store]
  rfl

/-- The immediately created arrow itself carries the caller's active ScriptOrModule.
Even the origin marker can be removed. This argument uses the closure's creation
site, and does not presume arbitrary callables are independent of the caller. -/
theorem drop_agreement (p : ReturnsThis opts t) (h : Heap) (ctx : ExecutionContext)
    (id inner : EnvId) (arrow it : ObjectId) :
    let d := destination h ctx id t arrow
    let a := p.closureAt h ctx id
    let u := a.ready (atStack d []) arrow inner it
    u.contexts = [context a.home arrow a.slots inner] ∧
    Agreement (a.ready d arrow inner it).contexts u.contexts := by
  intro d a u
  refine ⟨rfl,rfl,?_⟩
  change getActiveScriptOrModule (context a.home arrow a.slots inner ::
      releaseTop h.contexts) = getActiveScriptOrModule [context a.home arrow a.slots inner]
  have same : getActiveScriptOrModule (releaseTop h.contexts) = getActiveScriptOrModule h.contexts := by
    cases h.contexts <;> rfl
  have origin : (context a.home arrow a.slots inner).origin = getActiveScriptOrModule h.contexts := rfl
  generalize context a.home arrow a.slots inner = c at origin ⊢
  unfold getActiveScriptOrModule at *
  simp only [List.findSome?,origin]
  rw [same]
  cases h.contexts.findSome? (·.origin) <;> rfl

theorem single_frame (p : ReturnsThis opts t) (site : CallSite h ctx id recv)
    (free : Fresh (destination h ctx id t arrow) inner it) :
    let d := destination h ctx id t arrow
    let a := p.closureAt h ctx id
    let u := a.ready (atStack d []) arrow inner it
    u.contexts.length = 1 ∧
      Agreement (a.ready d arrow inner it).contexts u.contexts ∧
      u.envs id = h.envs id ∧ Exact δ u resolveThisBinding u recv := by
  intro d a u
  obtain ⟨e,env,value,_⟩ := site.outer
  have cap : Captured d arrow a recv := capture p env value
  have ne : id ≠ inner := by
    intro eq
    have saved : d.envs id = some (.function e) := env
    rw [eq,free.1] at saved
    contradiction
  exact ⟨rfl,(drop_agreement p h ctx id inner arrow it).2,EnvironmentRecords.elsewhere ne,
    cap.dropped.lookup free⟩

/-- This version is entered under the outer withContext. It restores no
callee stack, and leaves no caller marker under the arrow. -/
def dropTo (value : Value) : Program Value := do
  unless ← isCallable value do return ← .raise .typeError
  prepareForTailCall
  let selected ← Request.select ⟨value,.undefined,[]⟩
  Program.issue (.replaceContexts [])
  selected.invoke

def dropBody (t : OrdinaryFunctionSyntax) :=
  Program.bind (instantiateArrowFunctionExpression t none) dropTo

theorem drop_transfer :
    Runs δ (created h ctx id t arrow) (dropTo (.object arrow)) f out ↔
    Runs δ (atStack (destination h ctx id t arrow) []) (target arrow) f out := by
  let m := created h ctx id t arrow
  let cell := ArrowAudit.cell h ctx id t JSString.empty
  have live : m.objects arrow = some cell := Heap.get_set ..
  have test : Exact δ m (isCallable (.object arrow)) m true := by
    intro last res
    simp only [isCallable,Bind.bind,CollectionKeys.Methods.read_at live]
    exact ArrayInstances.done_iff
  have stage : Exact δ m prepareForTailCall (released m) () := fun _ _ => Effects.release_iff
  have saved : (released m).objects arrow = some cell := live
  have confirm : Exact δ (released m) (Request.select ⟨.object arrow,.undefined,[]⟩)
      (released m) ⟨arrow,.undefined,[]⟩ := by
    intro endHeap res
    have yes : cell.callable = true := rfl
    simp only [Request.select,Bind.bind,CollectionKeys.Methods.read_at saved,yes,ite_true]
    exact ArrayInstances.done_iff
  have replace : Exact δ (released m) (Program.issue (.replaceContexts []))
      (atStack (released m) []) () := by
    intro last res
    constructor
    · intro run
      cases run with
      | step c done => obtain ⟨rfl,rfl⟩ := HostLayer.startup c;cases done;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;exact .step .replaceContexts .done
  change Runs δ m _ _ _ ↔ _
  simp only [dropTo,Bind.bind,ProxyAudit.exact_bind test,ite_true,
    ProxyAudit.exact_bind stage,ProxyAudit.exact_bind confirm,ProxyAudit.exact_bind replace]
  rfl

theorem CallSite.dropBody_iff (site : CallSite h ctx id recv) (p : ReturnsThis opts t) :
    Runs machine h (dropBody t) f out ↔
      ∃ last, Transfer p h ctx id last ∧ f = atStack last [] ∧ out = .ok recv := by
  obtain ⟨e,env,bound,_⟩ := site.outer
  rw [dropBody,Conventions.steps_iff]
  constructor
  · rintro ⟨m,res,alloc,call⟩
    obtain ⟨fn,⟨c,i,name,present,lex,free,text,rfl⟩,rfl⟩ :=
      (ArrowAudit.instantiate t none).mp alloc
    rw [site.top] at present
    cases present
    rw [site.lex] at lex
    cases lex
    have empty : name = JSString.empty := Subtype.ext text
    subst name
    have cap := capture (ctx := ctx) (arrow := fn) p env bound
    obtain ⟨child,it,fresh,rfl,rfl⟩ := cap.dropped.called.mp (drop_transfer.mp call)
    exact ⟨_,⟨fn,child,it,free,fresh,rfl⟩,no_suspended _ _ _ _ _,rfl⟩
  · rintro ⟨_,⟨fn,child,it,free,fresh,rfl⟩,rfl,rfl⟩
    have cap := capture (ctx := ctx) (arrow := fn) p env bound
    refine ⟨_,_,(ArrowAudit.instantiate t none).mpr ⟨fn,⟨ctx,id,JSString.empty,site.top,
      site.lex,free,rfl,rfl⟩,rfl⟩,drop_transfer.mpr ?_⟩
    exact cap.dropped.called.mpr ⟨child,it,fresh,(no_suspended _ _ _ _ _).symm,rfl⟩

end Ecma262.Runtime.Tail.Resources.Mixed
