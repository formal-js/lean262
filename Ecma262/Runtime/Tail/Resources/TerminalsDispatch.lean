module

public import Ecma262.Runtime.Tail.Resources.TerminalsBase

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Terminals
open Forwarding (stacked)
open Effects (Target)
open CallableAudit (frame code finish afterSetup Concise)
open InvariantAudit.Callable (context)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {δ : Dispatch} {h f : Heap} {fn : ObjectId} {s : FunctionSlots} {c : Cell} {id : EnvId}
  {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv : Value} {body : Statement} {x : Target} {compiled : FunctionCode}
local notation "machine" => ecmaDispatch initial opts host policy

/-- Ordinary functions and arrows share this lookup and the delivery of
their completed result. No assumption on the initial caller realm. -/
structure Linked (h : Heap) (opts : ScriptSyntax.Options) (fn : ObjectId) (r : Realm)
    (s : FunctionSlots) (compiled : FunctionCode) : Prop where
  live : ∃ c, h.objects fn = some c ∧ c.flavor = .function s ∧ c.realm = some r ∧ c.callable = true
  translated : compileFunction r s opts = .ok compiled

theorem Linked.stack (link : Linked h opts fn r s compiled) (xs : ContextStack) :
    Linked (stacked h xs) opts fn r s compiled := ⟨link.live,link.translated⟩

theorem Linked.rules (link : Linked h opts fn r s compiled) :
    Forwarding.endTarget h ⟨fn,recv,args⟩ := by
  obtain ⟨c,live,kind,_,callable⟩ := link.live
  exact ⟨c,live,callable,by simp [Forwarding.owner,kind]⟩

def inside (r : Realm) (fn : ObjectId) (s : FunctionSlots) (id : EnvId)
    (compiled : FunctionCode) (recv : Value) (args : List Value) : Program Value := do
  if s.classConstructor then return ← .raise .typeError
  ordinaryCallBindThis (context r fn s id) s.thisMode recv
  evaluateFunctionBody r fn s compiled args

theorem Linked.enter (link : Linked h opts fn r s compiled) {out : Outcome Value} :
    Runs machine h (Runtime.invoke fn (.call recv args)) f out ↔
    ∃ id m, h.envs id = none ∧ Runs machine (frame h r fn s id)
      (exposeThrow r (inside r fn s id compiled recv args)) m out ∧ f = stacked m h.contexts := by
  obtain ⟨c,live,tag,home,_⟩ := link.live
  rw [StringInstances.invoke_iff live
    (InvariantAudit.Callable.call_dispatch tag home link.translated _ _ _)]
  constructor
  · intro work
    cases work with
    | step alloc rest =>
      obtain ⟨id,fresh,rfl,rfl⟩ := EnvironmentRecords.evidence alloc
      obtain ⟨m,go,back⟩ := GlobalAudit.restored.mp rest
      exact ⟨id,m,fresh,go,back⟩
  · rintro ⟨id,m,fresh,go,rfl⟩
    exact .step (.newEnv fresh) (GlobalAudit.restored.mpr ⟨m,go,rfl⟩)

theorem Linked.published (link : Linked h opts fn r s compiled) {out : Outcome Value}
    (step : Runs machine h (Runtime.invoke fn (.call recv args)) f out) :
    Effects.PublishedResult out := by
  obtain ⟨_,_,_,go,_⟩ := link.enter.mp step
  exact Effects.exposed go

/-- Full [[Call]] replay reduces to the body entered with a real fresh
function environment. All fresh choices in the original run are reused.
The caller's slot functions are never passed to the callee as data. -/
theorem Linked.terminal (link : Linked h opts fn r s compiled)
    (ready : ∀ xs id, h.envs id = none → Flex machine (frame (stacked h xs) r fn s id)
      (inside r fn s id compiled recv args)) :
    Terminal machine h ⟨fn,recv,args⟩ := by
  refine ⟨link.rules,?_,?_⟩
  · intro xs f out work
    exact (link.stack xs).published work
  · intro xs ys f out same work
    obtain ⟨id,m,fresh,go,rfl⟩ := (link.stack xs).enter.mp work
    obtain ⟨zs,_,moved⟩ := ((ready xs id fresh).expose r) (pushed (context r fn s id) same) go
    exact ⟨rfl,(link.stack ys).enter.mpr ⟨id,stacked m zs,fresh,moved,rfl⟩⟩

/-- A parameterless expression-bodied strict arrow, with arbitrary actual
arguments. Instantiate retains the fresh list iterator and the saved
generator frame and then executes the actual compiled statement. -/
theorem Linked.concise (link : Linked h opts fn r s (code body)) (shape : Concise s)
    (safe : ∀ xs id it, h.envs id = none → h.objects it = none → h.generators it = none →
      Flex machine (afterSetup (stacked h xs) r fn s args id it) (finish body)) :
    Terminal machine h ⟨fn,recv,args⟩ := by
  obtain ⟨c,seen,tag,home,_⟩ := link.live
  have rules (xs : ContextStack) {f out} :
      Runs machine (stacked h xs) (Runtime.invoke fn (.call recv args)) f out ↔
      CallableAudit.ExecutesBody machine (stacked h xs) r fn s args body f out :=
    CallableAudit.invoked shape seen tag home link.translated
  refine ⟨link.rules,?_,?_⟩
  · intro xs f out work
    exact (link.stack xs).published work
  · intro xs ys f out same work
    obtain ⟨id,it,m,env,obj,gen,go,rfl⟩ := (rules xs).mp work
    obtain ⟨zs,_,moved⟩ := ((safe xs id it env obj gen).expose r)
      (pushed (context r fn s id) same) go
    exact ⟨rfl,(rules ys).mpr ⟨id,it,stacked m zs,env,obj,gen,moved,rfl⟩⟩

end Ecma262.Runtime.Tail.Resources.Terminals
