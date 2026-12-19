module

public import Ecma262.Runtime.ProxyAudit.Frame

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open Proxy (Trap)
open Invariants (essential)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The draft's Proxy internal method table. IsArray and cycle detection
are implementation queries. Neither one maps to a handler method. -/
def table : Method α → Option (Key × (Trap → Program α))
  | .getProto => some (key "getPrototypeOf",Proxy.getProto)
  | .setProto p => some (key "setPrototypeOf",Proxy.setProto p)
  | .extensible => some (key "isExtensible",Proxy.extensible)
  | .prevent => some (key "preventExtensions",Proxy.prevent)
  | .own k => some (key "getOwnPropertyDescriptor",Proxy.own k)
  | .defineOwn k d => some (key "defineProperty",Proxy.defineOwn k d)
  | .has k => some (key "has",Proxy.has k)
  | .get k v => some (key "get",Proxy.get k v)
  | .set k v w => some (key "set",Proxy.set k v w)
  | .delete k => some (key "deleteProperty",Proxy.delete k)
  | .ownKeys => some (key "ownKeys",Proxy.ownKeys)
  | .call recv args => some (key "apply",Proxy.applyTrap recv args)
  | .construct args nt => some (key "construct",Proxy.constructTrap args nt)
  | .isArray | .protoCycle _ => none

theorem total (m : Method α) : (table m).isSome = essential m := by cases m <;> rfl

def current (h : Heap) (initial : Realm) :=
  (h.contexts.head?.map ExecutionContext.realm).getD initial

structure Active (h : Heap) (p t u : ObjectId) : Prop where
  live : ∃ c, h.objects p = some c ∧ c.flavor = .proxy (some (t,u)) ∧ c.typedArray = none

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {c obj fn : Cell}
    {f o t u p : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {args : List Value} {recv : Value} {slot : Option ObjectId}
    {m : Method α} {k : Key} {action : Trap → Program α}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem route (r : Realm) (t u : ObjectId) (row : table m = some (k,action)) :
    Proxy.active r t u m = Proxy.trap r t u k m action := by
  cases m <;> simp only [table,Option.some.injEq,Prod.mk.injEq] at row <;>
    first | contradiction | obtain ⟨rfl,rfl⟩ := row; rfl

theorem Active.body (ok : Active h p t u) (has : essential m = true) :
    Runs dispatch h (invoke p m) final out ↔
    Runs dispatch h (Proxy.active (current h initial) t u m) final out := by
  obtain ⟨c,found,tag,bare⟩ := ok.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,bare,Option.isSome_none,Bool.false_eq_true,
    ite_false,objectDispatch]
  cases m <;> first | rfl | contradiction

theorem Active.isArray (ok : Active h p t u) :
    Runs dispatch h (Runtime.isArray (.object p)) final out ↔
    Runs dispatch h (Runtime.isArray (.object t)) final out := by
  obtain ⟨c,found,tag,bare⟩ := ok.live
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,bare,Option.isSome_none,Bool.false_eq_true,
    ite_false,objectDispatch]
  rfl

/-- The handler and target are saved before GetMethod. The lookup can
run arbitrary code, even the revoker. All three continuations retain its
heap effects, and none reads the proxy slots again. -/
theorem Active.traps (ok : Active h p t u) (row : table m = some (k,action)) :
    let d := dispatch
    let r := current h initial
    let lookup := getMethod r (.object u) k
    Runs d h (invoke p m) final out ↔
    (∃ mid, Runs d h lookup mid (.ok none) ∧ Runs d mid (invoke t m) final out) ∨
    (∃ mid f, Runs d h lookup mid (.ok (some f)) ∧
      Runs d mid (action ⟨r,t,u,f⟩) final out) ∨
    ∃ err, Runs d h lookup final (.error err) ∧ out = .error err := by
  intro d r lookup
  rw [ok.body (by rw [← total,row]; rfl),route _ _ _ row,Proxy.trap]
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Conventions.question_iff]
  constructor
  · rintro (⟨mid,_|f,found,next⟩|bad)
    · exact .inl ⟨mid,found,next⟩
    · exact .inr (.inl ⟨mid,f,found,next⟩)
    · exact .inr (.inr bad)
  · rintro (⟨_,found,next⟩|⟨_,_,found,next⟩|bad)
    · exact .inl ⟨_,_,found,next⟩
    · exact .inl ⟨_,_,found,next⟩
    · exact .inr bad

theorem Active.fallback (ok : Active h p t u) (row : table m = some (k,action))
    (absent : Exact dispatch h (getMethod (current h initial) (.object u) k) mid none) :
    Runs dispatch h (invoke p m) final out ↔ Runs dispatch mid (invoke t m) final out := by
  rw [ok.body (by rw [← total,row]; rfl),route _ _ _ row,Proxy.trap]
  exact exact_bind absent

theorem Active.chosen (ok : Active h p t u) (row : table m = some (k,action))
    (present : Exact dispatch h (getMethod (current h initial) (.object u) k) mid (some f)) :
    Runs dispatch h (invoke p m) final out ↔
      Runs dispatch mid (action ⟨current h initial,t,u,f⟩) final out := by
  rw [ok.body (by rw [← total,row]; rfl),route _ _ _ row,Proxy.trap]
  exact exact_bind present

theorem Active.empty_handler (ok : Active h p t u) (has : essential m = true)
    (empty : h.objects u = some {base := Ordinary.create none}) :
    Runs dispatch h (invoke p m) final out ↔ Runs dispatch h (invoke t m) final out := by
  obtain ⟨⟨k,action⟩,row⟩ := Option.isSome_iff_exists.mp ((total m).trans has)
  apply ok.fallback row
  have no : Exact dispatch h (invoke u (.own k)) h none := by
    intro last out
    rw [StringInstances.invoke_iff empty (p := .done none) rfl]
    exact ArrayInstances.done_iff
  have proto : Exact dispatch h (invoke u .getProto) h none := by
    intro last out
    rw [StringInstances.invoke_iff empty (p := .done none) rfl]
    exact ArrayInstances.done_iff
  have read : Exact dispatch h (get u k) h .undefined := by
    intro last out
    rw [get,StringInstances.invoke_iff empty (p := ordinaryGet u k (.object u)) rfl]
    simp only [ordinaryGet,Bind.bind,exact_bind no,exact_bind proto]
    exact ArrayInstances.done_iff
  intro last out
  simp only [getMethod,getV,toObject,Bind.bind,pure,Program.bind,Program.done]
  exact (exact_bind read).trans ArrayInstances.done_iff

end Ecma262.Runtime.ProxyAudit
