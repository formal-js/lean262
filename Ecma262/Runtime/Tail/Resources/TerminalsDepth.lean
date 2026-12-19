module

public import Ecma262.Runtime.Tail.Resources.Terminals

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Terminals
open Forwarding (Site around stacked saved stage)
open Effects (Target)
open InvariantAudit.Callable (context)
set_option maxRecDepth 12288
set_option maxHeartbeats 2100000

variable {h f : Heap} {fn : ObjectId} {s : FunctionSlots} {r initial : Realm}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {t : OrdinaryFunctionSyntax} {prior : List Site} {a : Site}
  {out : Outcome Value}
local notation "machine" => ecmaDispatch initial opts host policy

/-- Replace both the forwarding prefix and the strict function's
tail transfer. The last site is arbitrary. This characterizes all
finite runs at the original [[Call]] boundary, in both directions.
The internal run begins at the last compact loop checkpoint. -/
theorem Linked.checkpoint (link : Linked h opts fn r s ⟨[],Mixed.body r t⟩)
    (shape : Mixed.Strict s) (p : Mixed.ReturnsThis opts t)
    (links : ∀ b ∈ prior ++ [a], b.live h) :
    Runs machine h (around ⟨fn,recv,[]⟩ (prior ++ [a])).invoke f out ↔
    saved machine h.contexts (stage .bounded h prior a) (Mixed.direct r fn s t recv) f out := by
  have ok : Terminal machine h ⟨fn,recv,[]⟩ := link.ordinary shape (.capture p)
  rw [(ok.agrees links).original,ok.call,
    ← ok.recover (Forwarding.inherited_source (prior ++ [a]) h.contexts .bounded) a.realm]
  apply exists_congr
  intro m
  apply and_congr_left
  intro _
  rw [Effects.expose_iff (fun go => ok.exposed go)]
  obtain ⟨_,found,kind,home,_⟩ := (link.stack
    (Forwarding.frames .bounded h.contexts (prior ++ [a]))).live
  exact Mixed.specialize found kind home shape link.translated p

/-- The bounds count the actual stacks at the last forwarding site,
at entry to the ordinary function body and during lexical this lookup
inside the arrow. The latter may keep only its own active frame. The
original receiver and the entire final non-stack heap are preserved. -/
theorem Linked.depth (link : Linked h opts fn r s ⟨[],Mixed.body r t⟩)
    (shape : Mixed.Strict s) (p : Mixed.ReturnsThis opts t)
    (links : ∀ b ∈ prior ++ [a], b.live h)
    (run : Runs machine h (around ⟨fn,recv,[]⟩ (prior ++ [a])).invoke f out) :
    let finalStage := stage .bounded h prior a
    out = .ok recv ∧ f.contexts = h.contexts ∧
    (stage .growing h prior a).contexts.length = h.contexts.length + prior.length + 1 ∧
    finalStage.contexts.length ≤ 2 ∧
    ∃ id obj it mid arrow child iterator,
      let here := context r fn s id
      let body := Mixed.ready finalStage r fn s id recv obj it
      let dest := Mixed.destination body here id t arrow
      let inner := (p.closureAt body here id).ready (stacked dest []) arrow child iterator
      Mixed.Activation finalStage r fn s id recv obj it p mid ∧
      body.contexts.length ≤ 3 ∧ inner.contexts.length = 1 ∧
      Runs machine (stacked dest []) (Lexical.target arrow) (stacked inner []) (.ok recv) ∧
      TemplateAudit.Exact machine inner resolveThisBinding inner recv ∧
      inner.envs id = some (.function (Mixed.initialized fn s recv obj)) ∧
      f = stacked inner h.contexts := by
  intro finalStage
  obtain ⟨g,go,rfl⟩ := (link.checkpoint shape p links).mp run
  obtain ⟨id,obj,it,mid,act,rfl,rfl⟩ := (Mixed.direct_iff shape p).mp go
  obtain ⟨full,limit,_⟩ := Forwarding.heights h prior a
  have site := Mixed.prepared finalStage r fn s id recv obj it
  obtain ⟨arrow,child,iterator,exec,one,_,preserved,lookup,matchHeap⟩ :=
    site.last (initial := initial) (host := host) (policy := policy) act.move
  refine ⟨rfl,rfl,full,limit,id,obj,it,mid,arrow,child,iterator,act,
    Nat.succ_le_succ limit,one,exec,lookup,?_,?_⟩
  · exact preserved.trans EnvironmentRecords.at_store
  · have eq := congrArg (fun u => stacked u h.contexts) matchHeap
    exact eq

end Ecma262.Runtime.Tail.Resources.Terminals
