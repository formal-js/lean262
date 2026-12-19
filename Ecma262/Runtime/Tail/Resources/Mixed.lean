module

public import Ecma262.Runtime.Tail.Resources.MixedRun

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open TemplateAudit (Exact)
open Lexical (Arrow atStack short target Fresh)
open Effects (released Request)
open InvariantAudit.Callable (context)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {h f : Heap} {δ : Dispatch} {opts : ScriptSyntax.Options} {initial r : Realm}
  {host : Host} {policy : Option Sort.Policy} {fn arrow obj it : ObjectId} {id : EnvId}
  {recv : Value} {out : Outcome Value} {s : FunctionSlots}
  {ctx : ExecutionContext} {t : OrdinaryFunctionSyntax} {p : ReturnsThis opts t}
local notation "machine" => ecmaDispatch initial opts host policy

def transfer (x : Value) : Program Value := do
  unless ← isCallable x do return ← .raise .typeError
  prepareForTailCall
  compact (← Request.select ⟨x,.undefined,[]⟩).fn

def lowered (t : OrdinaryFunctionSyntax) : Program Value :=
  Program.bind (instantiateArrowFunctionExpression t none) transfer

theorem compact_transfer :
    Runs δ (created h ctx id t arrow) (transfer (.object arrow)) f out ↔
    Runs δ (destination h ctx id t arrow) (compact arrow) f out := by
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
  change Runs δ m _ _ _ ↔ _
  simp only [transfer,Bind.bind,ProxyAudit.exact_bind test,ite_true,
    ProxyAudit.exact_bind stage,ProxyAudit.exact_bind confirm]
  rfl

/-- The compiled tail expression and the stack-bounded alternative have the
same finite executions, including the final heap, for any initial stack. -/
theorem CallSite.equivalent (site : CallSite h ctx id recv) (p : ReturnsThis opts t) :
    Runs machine h (evalValue r (expression r t)) f out ↔ Runs machine h (lowered t) f out := by
  obtain ⟨e,env,bound,_⟩ := site.outer
  rw [expression_compact p site.top site.lex env bound,lowered,Conventions.steps_iff]
  constructor
  · rintro ⟨arrow,free,run⟩
    exact ⟨_,_,(ArrowAudit.instantiate t none).mpr ⟨arrow,⟨ctx,id,JSString.empty,site.top,
      site.lex,free,rfl,rfl⟩,rfl⟩,compact_transfer.mpr run⟩
  · rintro ⟨m,res,alloc,call⟩
    obtain ⟨fn,⟨c,i,name,present,env,free,text,rfl⟩,rfl⟩ :=
      (ArrowAudit.instantiate t none).mp alloc
    rw [site.top] at present
    cases present
    rw [site.lex] at env
    cases env
    have empty : name = JSString.empty := Subtype.ext text
    subst name
    exact ⟨fn,free,compact_transfer.mp call⟩

/-- The shortened invocation uses the very same freshly allocated objects,
preserves the outer scope, and performs the receiver lookup on the shortened
stack. The bound is on active execution contexts at body entry. Neither the
heap nor the abstract derivation is claimed to be constant-sized. -/
theorem CallSite.bounded (site : CallSite h ctx id recv) (move : Transfer p h ctx id f) :
    ∃ arrow inner it,
      let d := destination h ctx id t arrow
      let a := p.closureAt h ctx id
      let u := a.ready (short d) arrow inner it
      h.objects arrow = none ∧ Fresh d inner it ∧
      Runs machine (short d) (target arrow) (atStack u (inheritedFrame d.contexts)) (.ok recv) ∧
      f = atStack u d.contexts ∧ u.contexts.length ≤ 2 ∧
      getActiveScriptOrModule u.contexts = getActiveScriptOrModule (a.ready d arrow inner it).contexts ∧
      u.envs inner = some (.function (.create arrow true id none)) ∧
      u.envs id = h.envs id ∧ Exact machine u resolveThisBinding u recv := by
  obtain ⟨e,env,bound,_⟩ := site.outer
  obtain ⟨arrow,inner,it,free,fresh,rfl⟩ := move
  let d := destination h ctx id t arrow
  let a := p.closureAt h ctx id
  have cap : Captured d arrow a recv := capture p env bound
  obtain ⟨_,size,active,lex,_⟩ := Lexical.entered d a arrow inner it
  refine ⟨arrow,inner,it,free,fresh,cap.trimmed.called.mpr ⟨_,_,fresh,rfl,rfl⟩,?_,size,
    active,lex,?_,cap.trimmed.lookup fresh⟩
  · exact (Lexical.swap d d.contexts d.contexts a arrow it inner).symm
  · have ne : id ≠ inner := by
      intro eq
      have saved : d.envs id = some (.function e) := env
      rw [eq,fresh.1] at saved
      contradiction
    exact EnvironmentRecords.elsewhere ne

theorem Activation.after (act : Activation h r fn s id recv obj it p f) :
    f.contexts = ({realm := r,function := some fn,origin := s.origin} : ExecutionContext)
      :: h.contexts ∧ f.envs id = some (.function (initialized fn s recv obj)) ∧
    (initialized fn s recv obj).thisBinding = .initialized recv ∧
    (initialized fn s recv obj).bindings (lit "arguments") =
      some ⟨.immutableBinding false,some (.object obj)⟩ := by
  refine ⟨?_,act.move.retains EnvironmentRecords.at_store,rfl,?_⟩
  · obtain ⟨_,_,_,_,_,rfl⟩ := act.move
    rfl
  · simp only [initialized,Declarative.put,ite_true]
    rfl

end Ecma262.Runtime.Tail.Resources.Mixed
