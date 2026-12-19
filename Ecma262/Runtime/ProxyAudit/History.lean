module

public import Ecma262.Runtime.ProxyAudit.Routing
public import Ecma262.Runtime.CollectionAbruptBase

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open Invariants
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {r initial : Realm} {h final : Heap} {c : Cell} {p : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {m : Method α} {trace : List Invocation}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem published (live : h.objects p = some c) (tag : c.flavor = .proxy none)
    (bare : c.typedArray = none) (has : essential m = true) (caller : Realm) :
    Runs dispatch h (exposeThrow caller (invoke p m)) final out ↔
    ∃ err, h.objects err = none ∧
      final = h.set err (errorCell (caller.errorProto (.native .typeError))) ∧
      out = .error (.thrown (.object err)) := by
  cases out with
  | ok v =>
    rw [BufferConstructors.exposed_ok,post_iff live tag bare m has]
    simp
  | error abrupt =>
    rw [CollectionAbrupt.expose_error]
    constructor
    · rintro ⟨_,_,invoked,pub⟩
      obtain ⟨rfl,eq⟩ := (post_iff live tag bare m has).mp invoked
      cases eq
      obtain ⟨err,fresh,rfl,rfl⟩ := pub
      exact ⟨_,fresh,rfl,rfl⟩
    · rintro ⟨err,fresh,rfl,eq⟩
      cases eq
      exact ⟨_,.fault .typeError,(post_iff live tag bare m has).mpr ⟨rfl,rfl⟩,err,fresh,rfl,rfl⟩

def addressed (p : ObjectId) : Observation → Prop
  | .answer t _ _ => t = p

/-- A history restricted to the revoked identity. Every method may have
different input keys, receivers, arguments and NewTarget. The result is
uniform for arbitrary histories that came before, even on a closed proxy. -/
theorem revoked_history (run : Trace initial dispatch (fun _ => False) h trace final)
    (onlyProxy : ∀ step ∈ trace, addressed p step.event)
    (live : h.objects p = some c) (tag : c.flavor = .proxy none)
    (bare : c.typedArray = none) (ctor : c.constructor = true → c.callable = true)
    (seen : Ledger) (revocable : ObjectId → Prop) :
    final.objects p = some c ∧ respects dispatch seen trace ∧ persistentAbsence dispatch seen trace ∧
      ∀ step ∈ trace,
        (∀ o k, missingOK o k step.event) ∧ ordinaryTransition step.before step.after ∧
          exoticTransition revocable step.before step.after := by
  induction run with
  | nil => exact ⟨live,⟨rfl,trivial⟩,trivial,by simp⟩
  | @cons step steps finish first rest ih =>
    obtain ⟨before,after,⟨id,op,out⟩⟩ := step
    have atProxy : id = p := onlyProxy _ (.head _)
    subst id
    obtain ⟨⟨has,⟨obj,old,supported⟩,action⟩,_⟩ := first.resolve_right id
    cases Option.some.inj (live.symm.trans old)
    change before.objects p = some c at live
    change Runs dispatch before (exposeThrow (current before initial) (invoke p op)) after out at action
    obtain ⟨err,fresh,rfl,rfl⟩ := (published live tag bare has _).mp action
    change before.objects err = none at fresh
    have keep (o : ObjectId) (cell : Cell) (old : before.objects o = some cell) :
        (before.set err (errorCell ((current before initial).errorProto (.native .typeError)))).objects o =
          some cell := by
      have ne : o ≠ err := by
        intro eq
        have bad := old.symm.trans ((congrArg before.objects eq).trans fresh)
        cases bad
      exact (Heap.get_other _ _ _ _ ne).trans old
    obtain ⟨endLive,⟨checked,obligations⟩,persistent,safe⟩ :=
      ih (fun _ mem => onlyProxy _ (.tail _ mem)) (keep _ _ live)
    have missing (o : ObjectId) (k : Key) :
        missingOK o k (.answer p op (.error (.thrown (.object err)))) := by
      cases op <;> trivial
    refine ⟨endLive,⟨?_,⟨⟨⟨_,live,supported,ctor⟩,trivial⟩,obligations⟩⟩,
      ⟨?_,persistent⟩,?_⟩
    · change ((essential op && true) && checkFrom seen (steps.map Invocation.event)) = true
      rw [has,checked]; rfl
    · intro o k _ _ later mem
      rcases List.mem_cons.mp mem with eq|tail
      · subst later; exact missing o k
      · exact (safe _ tail).1 o k
    · intro later mem
      rcases List.mem_cons.mp mem with eq|tail
      · subst later; exact ⟨missing,transitions keep revocable⟩
      · exact safe _ tail

end Ecma262.Runtime.ProxyAudit
