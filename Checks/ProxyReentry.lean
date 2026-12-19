import Ecma262.Runtime.ProxyReentry.Observation
import Ecma262.Runtime.InvariantAudit.InheritedLookup

namespace Checks.ProxyReentry
open Ecma262 Ecma262.Runtime Runtime.Invariants Runtime.ProxyAudit
open Runtime.ProxyReentry Runtime.InvariantAudit.Inherited
open Runtime.TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def keyA : Key := key "A"
def target : ObjectId := ⟨0⟩
def handler : ObjectId := ⟨1⟩
def rev : ObjectId := ⟨2⟩
def proxy : ObjectId := ⟨3⟩
def frozen : Property := ⟨.data .null false,true,false⟩
def obj : Cell := {base := ((Ordinary.create none).put keyA frozen).preventExtensions}
def traps : Cell := {base := (Ordinary.create none).put (key "ownKeys") ⟨.accessor (some rev) none,true,true⟩}
def pc := CollectionConstructors.proxyCell target handler obj
def start (r : Realm) : Heap :=
  {envs := fun _ => none, objects := fun id => if id = target then some obj
    else if id = handler then some traps
    else if id = rev then some (revoker r proxy)
    else if id = proxy then some pc else none}
def last (r : Realm) : Heap := cleared (start r) rev proxy (revoker r proxy) pc

theorem before (r : Realm) {m : Method α} {k : Key} {action : Proxy.Trap → Program α}
    (row : table m = some (k,action)) (miss : traps.base.own k = none) {out : Outcome α} :
    Runs (ecmaDispatch r) (start r) (invoke proxy m) (start r) out ↔
      Runs (ecmaDispatch r) (start r) (invoke target m) (start r) out := by
  have here : OrdinaryAt (ecmaDispatch r) (start r) handler traps := by
    refine ⟨rfl,?_⟩
    intro β op common
    cases op <;> first | contradiction | rfl
  have found : Exact (ecmaDispatch r) (start r) (invoke handler (.get k (.object handler)))
      (start r) .undefined := (InvariantAudit.Inherited.Path.stop here miss rfl).get True.intro _
  have active : Active (start r) proxy target handler := ⟨pc,rfl,rfl,rfl⟩
  apply active.fallback row
  intro final result
  simp only [getMethod,getV,toObject,Bind.bind,pure,Program.bind,Program.done]
  exact (exact_bind found).trans ArrayInstances.done_iff

def first (r : Realm) : Invocation := ⟨start r,start r,normal proxy .extensible false⟩
def second (r : Realm) : Invocation := ⟨start r,start r,normal proxy (.own keyA) (some frozen)⟩
def third (r : Realm) : Invocation := ⟨start r,last r,normal proxy .ownKeys [keyA]⟩
def steps (r : Realm) := [first r,second r,third r]

theorem sample (r : Realm) : Runs (ecmaDispatch r) (start r) (invoke proxy .ownKeys)
    (last r) (.ok [keyA]) ∧ ¬closedResult (ecmaDispatch r) (start r) (last r) proxy .ownKeys [keyA] := by
  have keys : Runs (ecmaDispatch r) (last r) (invoke target .ownKeys) (last r) (.ok [keyA]) := by
    rw [StringInstances.invoke_iff (c := obj) (p := .done obj.base.ownPropertyKeys) rfl rfl]
    exact ArrayInstances.done_iff.mpr ⟨rfl, by
      change Except.ok [keyA] = Except.ok (((Ordinary.create none).put keyA frozen).preventExtensions.ownPropertyKeys)
      congr 1
      decide +kernel⟩
  have pair := forwarded_keys (h := start r) (obj := pc) (proxy := proxy) (u := handler)
    (handler := traps) (rev := rev) (r := r) (setter := none) (e := true) (b := true)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) keys
  exact ⟨pair.1,fun ok => List.cons_ne_nil _ _ (pair.2.mp ok)⟩

theorem trace (r : Realm) : Trace r (ecmaDispatch r) (fun _ => False) (start r) (steps r) (last r) := by
  have ext : Runs (ecmaDispatch r) (start r) (invoke proxy .extensible) (start r) (.ok false) := by
    rw [before r (k := key "isExtensible") (action := Proxy.extensible) rfl rfl]
    rw [StringInstances.invoke_iff (c := obj) (p := .done false) rfl rfl]
    exact ArrayInstances.done_iff.mpr ⟨rfl,rfl⟩
  have own : Runs (ecmaDispatch r) (start r) (invoke proxy (.own keyA)) (start r) (.ok (some frozen)) := by
    rw [before r (k := key "getOwnPropertyDescriptor") (action := Proxy.own _) rfl rfl]
    exact (plain_property (c := obj) rfl rfl rfl keyA _ _).mpr ⟨rfl,rfl⟩
  refine .cons (step := first r) (.inl ⟨⟨rfl,⟨pc,rfl,rfl⟩,Runs.expose_normal _ ext⟩,True.intro⟩) ?_
  refine .cons (step := second r) (.inl ⟨⟨rfl,⟨pc,rfl,rfl⟩,Runs.expose_normal _ own⟩,True.intro⟩) ?_
  exact .cons (step := third r) (.inl ⟨⟨rfl,⟨pc,rfl,rfl⟩,
    Runs.expose_normal _ (sample r).1⟩,True.intro⟩) .nil

/-- The earlier frozen key is required in the list. The actual answer
ledger accepts this run. The post-state probe equivalence rejects it. -/
theorem distinction (r : Realm) :
    Trace r (ecmaDispatch r) (fun _ => False) (start r) (steps r) (last r) ∧
    Invariants.check ((steps r).map Invocation.event) = true ∧
    ¬Invariants.respects (ecmaDispatch r) Invariants.initial (steps r) := by
  refine ⟨trace r,?_,fun ok => (sample r).2 (ok.2.2.2.1.2.2 rfl)⟩
  change Invariants.check [normal proxy .extensible false,normal proxy (.own keyA) (some frozen),
    normal proxy .ownKeys [keyA]] = true
  decide +kernel

end Checks.ProxyReentry
