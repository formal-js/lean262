module

public import Ecma262.Runtime.CallableAuditHistoryNested
public import Ecma262.Runtime.ProxyAudit.Reentrant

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

inductive Attempt : Type → Type where
  | get (k : Key) (recv : Value) : Attempt Value
  | set (k : Key) (val recv : Value) : Attempt Bool
  | has (k : Key) : Attempt Bool
  | delete (k : Key) : Attempt Bool

namespace Attempt

def method : Attempt α → Method α
  | .get k recv => .get k recv
  | .set k val recv => .set k val recv
  | .has k => .has k
  | .delete k => .delete k

def name : Attempt α → Key
  | .get .. => key "get"
  | .set .. => key "set"
  | .has .. => key "has"
  | .delete .. => key "deleteProperty"

def arguments : Attempt α → List Value
  | .get k recv => [keyValue k,recv]
  | .set k val recv => [keyValue k,val,recv]
  | .has k | .delete k => [keyValue k]

def action : Attempt α → Proxy.Trap → Program α
  | .get k recv => Proxy.get k recv
  | .set k val recv => Proxy.set k val recv
  | .has k => Proxy.has k
  | .delete k => Proxy.delete k

theorem row (q : Attempt α) : ProxyAudit.table q.method = some (q.name,q.action) := by
  cases q <;> rfl

def hidden (b : Ordinary) (k : Key) : Bool :=
  match b.own k with
  | none => true
  | some prop => prop.configurable && b.extensible

def allowed (b : Ordinary) : Attempt α → α → Bool
  | .get k _, result => Proxy.validGet result (b.own k)
  | .set k val _, result => !result || Proxy.validSet val (b.own k)
  | .has k, result => result || hidden b k
  | .delete k, result => !result || hidden b k

def answer (r : Realm) (res : Value) : Attempt α → α
  | .get .. => res
  | .set .. | .has .. | .delete .. => res.toBoolean r.options.web

/-- The trap may change the property it reports. The ordinary backing
object used here is always the one at return from the trap. -/
def finish (r : Realm) (b : Ordinary) (q : Attempt α) : Outcome Value → Outcome α
  | .error why => .error why
  | .ok res =>
    let v := q.answer r res
    if q.allowed b v then .ok v else .error (.fault .typeError)

def after (r : Realm) (t : ObjectId) (res : Value) : Attempt α → Program α
  | .get k _ => do
    unless Proxy.validGet res (← invoke t (.own k)) do return ← .raise .typeError
    return res
  | .set k val _ => do
    unless res.toBoolean r.options.web do return false
    unless Proxy.validSet val (← invoke t (.own k)) do return ← .raise .typeError
    return true
  | .has k => do
    let b := res.toBoolean r.options.web
    if !b then Proxy.canHide t (← invoke t (.own k))
    return b
  | .delete k => do
    unless res.toBoolean r.options.web do return false
    Proxy.canHide t (← invoke t (.own k))
    return true

theorem split_action (q : Attempt α) (a : Proxy.Trap) :
    q.action a = Program.bind (a.run q.arguments) (fun res => q.after a.r a.target res) := by
  cases q <;> simp only [action,arguments,Proxy.get,Proxy.set,Proxy.has,Proxy.delete,
    Proxy.Trap.test,Bind.bind,Program.bind_assoc] <;> rfl

theorem extensible (atT : OrdinaryAt δ h t c) :
    Exact δ h (isExtensible t) h c.base.extensible := by
  intro last out
  rw [isExtensible,StringInstances.invoke_iff atT.live (p := .done c.base.extensible)
    (atT.methods .extensible True.intro)]
  exact ArrayInstances.done_iff

theorem after_iff {ans : Outcome α} (q : Attempt α) (res : Value) (atT : OrdinaryAt δ h t c) :
    Runs δ h (q.after r t res) f ans ↔ f = h ∧ ans = q.finish r c.base (.ok res) := by
  cases q with
  | get k recv =>
    cases yes : Proxy.validGet res (c.base.own k) <;>
      simp only [after,Bind.bind,ProxyAudit.exact_bind (atT.own k),finish,allowed,answer,yes] <;>
      exact ArrayInstances.done_iff
  | set k v recv =>
    cases b : res.toBoolean r.options.web
    · simp only [after,finish,allowed,answer,b]
      exact ArrayInstances.done_iff
    cases yes : Proxy.validSet v (c.base.own k) <;>
      simp only [after,finish,allowed,answer,b,ite_true,Bind.bind,ProxyAudit.exact_bind (atT.own k),yes] <;>
      exact ArrayInstances.done_iff
  | has k | delete k =>
    cases b : res.toBoolean r.options.web <;>
      simp only [after,finish,allowed,answer,b] <;> first | exact ArrayInstances.done_iff | skip
    cases own : c.base.own k with
    | none =>
      simp only [hidden,own,ite_true,Bool.not_false,Bind.bind,
        ProxyAudit.exact_bind (atT.own k)]
      exact ArrayInstances.done_iff
    | some p =>
      rcases p with ⟨_,_,_|_⟩
      · simp only [hidden,own,ite_true,Bool.not_false,Bind.bind,
          ProxyAudit.exact_bind (atT.own k)]
        exact ArrayInstances.done_iff
      cases ext : c.base.extensible <;>
        simp only [hidden,own,ite_true,Bool.not_false,Bind.bind,Program.bind_assoc,
          ProxyAudit.exact_bind (atT.own k),Proxy.canHide,ProxyAudit.exact_bind (extensible atT),ext] <;>
        exact ArrayInstances.done_iff

end Attempt

end Ecma262.Runtime.CallableAudit.Traps
