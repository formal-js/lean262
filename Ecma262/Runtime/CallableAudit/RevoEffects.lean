module

public import Ecma262.Runtime.CallableAudit.History
public import Ecma262.Runtime.ProxyAudit.History

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Revocation
open Invariants InvariantAudit InvariantAudit.Inherited Nested Traps
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
open ProxyAudit (Active current)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f mid origin : Heap} {p t u fn : ObjectId} {c : Cell} {k : Key}
  {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {seen : Ledger} {history : Invariants.History}
local notation "D" => engine r opts host policy
variable {rev : ObjectId} {rc pc : Cell} {owner : Realm} {args : List Value}
    {recv : Value} {q : Attempt α} {ans : Outcome α}

/-- The revocation closure and the live proxy may have their own
properties. The revoker's realm can differ from the caller's. -/
structure Armed (h : Heap) (p t u rev : ObjectId) (pc rc : Cell) : Prop where
  proxy : h.objects p = some pc
  pair : pc.flavor = .proxy (some (t,u))
  bare : pc.typedArray = none
  constructors : pc.constructor = true → pc.callable = true
  revoke : h.objects rev = some rc
  slot : rc.flavor = .revoker (some p)
  callable : rc.callable = true
  realm : ∃ owner, rc.realm = some owner

theorem Armed.ne (live : Armed h p t u rev pc rc) : rev ≠ p := by
  intro eq;subst rev
  cases Option.some.inj (live.proxy.symm.trans live.revoke)
  exact (show False from by have impossible := live.slot;rw [live.pair] at impossible;contradiction)

theorem Armed.run (live : Armed h p t u rev pc rc) (keep : Callable.Extends h mid) :
    Exact D mid (call (.object rev) recv args) (ProxyAudit.cleared mid rev p rc pc) .undefined := by
  obtain ⟨owner,realm⟩ := live.realm
  exact ProxyAudit.first_call (keep _ _ live.revoke) live.slot realm live.callable
    (keep _ _ live.proxy) live.ne _ _

/-- The heap on entry to the one-shot clearing operation may include
fresh call frames. The rest of the trap may mutate data, delete
properties, call other ordinary functions or materialize a throw. -/
def Effect (h f : Heap) (p t u rev : ObjectId) : Prop :=
  f.contexts = h.contexts ∧ ∃ pc rc mid, Armed h p t u rev pc rc ∧
    Callable.Extends h mid ∧ Move (ProxyAudit.cleared mid rev p rc pc) f

theorem Effect.later (eff : Effect h mid p t u rev) (more : Restored mid f) :
    Effect h f p t u rev := by
  obtain ⟨stack,pc,rc,before,live,keep,after⟩ := eff
  exact ⟨more.stack.trans stack,pc,rc,before,live,keep,after.trans more.toMove⟩

structure Dead (h : Heap) (p rev : ObjectId) : Prop where
  proxy : ∃ obj, h.objects p = some obj ∧ obj.flavor = .proxy none ∧ obj.typedArray = none ∧
    (obj.constructor = true → obj.callable = true)
  revoker : ∃ fn owner, h.objects rev = some fn ∧ fn.flavor = .revoker none ∧
    fn.realm = some owner ∧ fn.callable = true

theorem Effect.dead (eff : Effect h f p t u rev) : Dead f p rev := by
  obtain ⟨_,pc,rc,before,live,keep,after⟩ := eff
  obtain ⟨proxy,closed,_⟩ := ProxyAudit.after_clear before rc pc live.ne live.pair
  obtain ⟨_,gone,_⟩ := after.bases _ _ proxy
  obtain ⟨_,cleared,_⟩ := after.bases _ _ closed
  obtain ⟨owner,tag⟩ := live.realm
  exact ⟨⟨_,gone,rfl,live.bare,live.constructors⟩,⟨_,owner,cleared,rfl,tag,live.callable⟩⟩

theorem Dead.repeat (dead : Dead h p rev) (recv : Value) (args : List Value) :
    Exact D h (call (.object rev) recv args) h .undefined := by
  obtain ⟨_,_,found,tag,owner,on⟩ := dead.revoker
  exact ProxyAudit.repeated found tag owner on recv args

theorem Dead.later (dead : Dead h p rev) (keep : Callable.Extends h f) : Dead f p rev := by
  obtain ⟨⟨_,proxy,rest⟩,_,_,fn,free⟩ := dead
  exact ⟨⟨_,keep _ _ proxy,rest⟩,_,_,keep _ _ fn,free⟩

theorem Effect.target (eff : Effect h f p t u rev)
    (found : h.objects t = some c) (kind : Callable.Kind opts c) :
    ∃ z, f.objects t = some z ∧ Callable.Kind opts z ∧ Preserves c.base z.base := by
  obtain ⟨_,pc,rc,before,live,keep,after⟩ := eff
  have neither : t ≠ rev := by
    intro same
    have eq := live.revoke
    rw [← same,found] at eq
    cases eq
    have bad := live.slot
    cases kind with
    | plain ok => rw [ok.flavor] at bad;contradiction
    | function tag => rw [tag] at bad;contradiction
  have other : t ≠ p := by
    intro same
    have eq := live.proxy
    rw [← same,found] at eq
    cases eq
    have bad := live.pair
    cases kind with
    | plain ok => rw [ok.flavor] at bad;contradiction
    | function tag => rw [tag] at bad;contradiction
  obtain ⟨_,_,_,rest⟩ := ProxyAudit.after_clear before rc pc live.ne live.pair
  obtain ⟨_,last,ok,_⟩ := after.change _ _ ((rest t neither other).trans (keep _ _ found))
  exact ⟨_,last,kind.update _,ok⟩


/-- In particular, a successful revocation does not change the
proxy's ability to receive call and construct requests. -/
theorem Effect.transitions (eff : Effect h f p t u rev)
    {revocable : ObjectId → Prop} (allowed : revocable p) :
    ordinaryTransition h f ∧ exoticTransition revocable h f := by
  obtain ⟨_,pc,rc,before,live,keep,after⟩ := eff
  obtain ⟨ordinary,exotic⟩ := ProxyAudit.clear_transitions (keep _ _ live.revoke) live.slot
    (keep _ _ live.proxy) live.pair live.ne revocable allowed
  constructor
  · intro o obj old plain
    obtain ⟨cell,hit,fam,pres⟩ := ordinary _ _ (keep _ _ old) plain
    obtain ⟨_,last,ok,_⟩ := after.change _ _ hit
    exact ⟨_,last,fam,pres.trans ok⟩
  intro o obj old special
  obtain ⟨cell,hit,fam,tag⟩ := exotic _ _ (keep _ _ old) special
  obtain ⟨_,last,stable⟩ := after.bases _ _ hit
  refine ⟨_,last,fam,?_⟩
  cases eq : obj.flavor <;> rw [eq] at tag <;> first | exact tag | skip
  exact ⟨tag.1,tag.2.1,stable.parent.trans tag.2.2⟩

theorem Dead.invoke (dead : Dead h p rev) (m : Method α) (has : essential m = true) :
    Runs D h (Runtime.invoke p m) f ans ↔ f = h ∧ ans = .error (.fault .typeError) := by
  obtain ⟨_,live,tag,bare,_⟩ := dead.proxy
  exact ProxyAudit.post_iff live tag bare m has

theorem Dead.observe (dead : Dead h p rev) (m : Method α) (has : essential m = true) :
    Runs D h (exposeThrow (current h r) (Runtime.invoke p m)) f ans ↔
      ∃ err, h.objects err = none ∧
        f = h.set err (errorCell ((current h r).errorProto (.native .typeError))) ∧
        ans = .error (.thrown (.object err)) := by
  obtain ⟨_,live,tag,bare,_⟩ := dead.proxy
  exact ProxyAudit.published live tag bare has _

end Ecma262.Runtime.CallableAudit.Revocation
