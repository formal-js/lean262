module

public import Ecma262.Runtime.CallableAudit.Guard

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Traps
open Invariants InvariantAudit InvariantAudit.Inherited Nested
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
open ProxyAudit (Active current)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f mid origin : Heap} {p t u fn : ObjectId} {c : Cell} {k : Key}
  {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {seen : Ledger} {history : History}
local notation "D" => engine r opts host policy

/-- Maps the proxy's observations to an ordinary target. Forwarding
queries never call user code on the handler. Other handler keys need
no restrictions until they are requested. -/
structure Link (opts : ScriptSyntax.Options) (h : Heap) (p t u : ObjectId) (target : Cell) : Prop where
  active : Active h p t u
  calls : ∀ obj, h.objects p = some obj → obj.constructor = true → obj.callable = true
  found : h.objects t = some target
  kind : Callable.Kind opts target
  full : Full h target.base
  handler : ∃ obj, h.objects u = some obj ∧ obj.flavor = .ordinary ∧ obj.typedArray = none ∧
    obj.base.extensible = false ∧ obj.base.prototype = none ∧
    obj.base.own (key "getOwnPropertyDescriptor") = none ∧
    obj.base.own (key "isExtensible") = none ∧ obj.base.own (key "ownKeys") = none ∧
    obj.base.own (key "getPrototypeOf") = none

theorem Link.later (link : Link opts h p t u c) (move : Move h f) :
    ∃ z, Link opts f p t u z ∧ Preserves c.base z.base := by
  obtain ⟨proxy,alive,tag,untyped⟩ := link.active.live
  obtain ⟨_,next,_⟩ := move.bases _ _ alive
  obtain ⟨obj,handler,plain,no,closed,root,own,ext,keys,proto⟩ := link.handler
  obtain ⟨_,newer,ok,_⟩ := move.change _ _ handler
  obtain ⟨shut,last,missing⟩ := ok.closed closed
  obtain ⟨_,target,transfer,full⟩ := move.change _ _ link.found
  refine ⟨_,⟨⟨_,next,tag,untyped⟩,?_,target,link.kind.update _,full link.full,
    _,newer,plain,no,shut,last.trans root,missing _ own,missing _ ext,missing _ keys,missing _ proto⟩,
    transfer⟩
  intro v eq;rw [next] at eq;cases eq;exact link.calls proxy alive

def Forwards (k : Key) := k = key "getOwnPropertyDescriptor" ∨ k = key "isExtensible" ∨
  k = key "ownKeys" ∨ k = key "getPrototypeOf"

theorem Link.forward {a : Proxy.Trap → Program α} {m : Method α} {out : Outcome α}
    (link : Link opts h p t u c) (row : ProxyAudit.table m = some (k,a)) (query : Forwards k) :
    Runs D h (invoke p m) f out ↔ Runs D h (invoke t m) f out := by
  apply link.active.fallback row
  obtain ⟨obj,handler,plain,no,closed,root,own,ext,keys,proto⟩ := link.handler
  have miss : obj.base.own k = none := by
    rcases query with rfl|rfl|rfl|rfl <;> assumption
  have here : OrdinaryAt D h u obj := by
    refine ⟨handler,?_⟩
    intro β op common
    cases op <;> first | contradiction | simp [engine,ecmaDispatch,runtimeDispatch,plain,no,objectDispatch]
  have lookup : Exact D h (invoke u (.get k (.object u))) h .undefined :=
    (Path.stop here miss root).get True.intro _
  intro last out
  simp only [getMethod,getV,toObject,Bind.bind,pure,Program.bind,Program.done]
  exact (ProxyAudit.exact_bind lookup).trans ArrayInstances.done_iff

theorem Link.own (link : Link opts h p t u c) (k : Key) :
    Exact D h (invoke p (.own k)) h (c.base.own k) := by
  intro last out
  rw [link.forward (a := Proxy.own k) rfl (.inl rfl)]
  exact (OrdinaryAt.of_kind link.found link.kind).own k _ _

theorem Link.absent (link : Link opts h p t u c) (missing : Invariants.absent D h p k) :
    c.base.own k = none := by
  obtain ⟨⟨f,run⟩,_⟩ := missing
  have eq := ((link.own (r := r) (host := host) (policy := policy) _ _ _).mp run).2
  exact (Except.ok.inj eq).symm

theorem Link.observable (link : Link opts h p t u c) (k : Key) :
    k ∈ c.base.ownPropertyKeys ↔ observableOwn D h p k := by
  rw [ordinaryKeysDomain]
  constructor
  · intro yes
    have get := link.own (r := r) (host := host) (policy := policy) k
    cases eq : c.base.own k with
    | none => rw [eq] at yes;contradiction
    | some a => rw [eq] at get;exact ⟨a,_,get.run⟩
  rintro ⟨a,g,run⟩
  have eq := ((link.own (r := r) (host := host) (policy := policy) _ _ _).mp run).2
  rw [← Except.ok.inj eq];rfl

/-- Frozen own data properties select the hook. Its code may modify
the handler, the target and other reachable objects. -/
def Hook (opts : ScriptSyntax.Options) (h : Heap) (u : ObjectId) (q : Attempt α) (fn : ObjectId) :=
  Plan opts h fn ∧ ∃ obj e, h.objects u = some obj ∧
    obj.base.own q.name = some ⟨.data (.object fn) false,e,false⟩

theorem Hook.later {q : Attempt α} (hook : Hook opts h u q fn) (move : Move h f) :
    Hook opts f u q fn := by
  obtain ⟨plan,obj,e,live,prop⟩ := hook
  obtain ⟨_,later,keeps,_⟩ := move.change _ _ live
  obtain ⟨v,hit,ok⟩ := keeps.retained _ _ prop rfl
  rcases (locked rfl ok).2 with ⟨_,bad⟩|rfl
  · cases bad
  exact ⟨plan.later move,_,e,later,hit⟩

theorem Hook.selected {q : Attempt α}
    (hook : Hook opts h u q fn) (link : Link opts h p t u c) :
    Exact D h (getMethod (current h r) (.object u) q.name) h (some fn) := by
  obtain ⟨plan,obj,e,live,prop⟩ := hook
  obtain ⟨_,handler,tag,bare,_⟩ := link.handler
  rw [live] at handler;cases handler
  obtain ⟨_,found,callable⟩ := (plan.sound (r := r) (host := host) (policy := policy)
    _ (.refl _)).1 _ rfl
  exact ProxyAudit.plain_method live tag bare prop found callable _

end Ecma262.Runtime.CallableAudit.Traps
