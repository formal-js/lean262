module

public import Ecma262.Runtime.DateAudit.Updates
public import Ecma262.Runtime.DateAudit.Roundtrip
public import Ecma262.Runtime.DateAudit.Host

@[expose] public section

namespace Ecma262.Runtime.DateAudit
open ReferenceRecords
open WeakConstructors (enter)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {fn o : ObjectId} {c : Cell} {op : Operation}
  {args : List Value} {recv : Value} {out : Outcome Value}
  {alias getter setter : Bool} {err : Abrupt}

local notation "dispatch" => ecmaDispatch initial opts host policy

theorem guarded (json : op ≠ .standard .toJSON) (hint : op ≠ .standard .toPrimitive)
    (δ : Dispatch) (r : Realm) (recv : Value) (args : List Value) :
    ∃ next, action δ r recv args op = followed (verify recv) next := by
  cases op with
  | standard k => cases k <;> first | contradiction | exact ⟨_,rfl⟩
  | _ => exact ⟨_,rfl⟩

theorem Linked.fault (link : Linked r h op fn) {kind : Fault}
    (fail : ∀ m ans, action dispatch r recv args op (enter h r fn) m ans ↔
        ReferenceRecords.failure kind (enter h r fn) m ans) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
      ∃ id, h.objects id = none ∧
        final = h.set id (errorCell (r.errorProto (.native kind))) ∧
        out = .error (.thrown (.object id)) := by
  rw [link.action_iff]
  cases out with
  | ok v => simp [MathAudit.Public,fail,ReferenceRecords.failure]
  | error e =>
    simp only [MathAudit.Public,fail,ReferenceRecords.failure]
    constructor
    · rintro ⟨last,done,mid,raw,⟨rfl,eq⟩,published⟩
      cases eq
      obtain ⟨id,free,rfl,rfl⟩ := published
      exact ⟨id,free,done,rfl⟩
    · rintro ⟨id,free,rfl,eq⟩
      cases eq
      exact ⟨_,rfl,_,_,⟨rfl,rfl⟩,id,free,rfl,rfl⟩

/-- The TypeError is allocated in the realm of the method, even if
the call originates in a different realm. No argument coercion occurs. -/
theorem Linked.type_error (link : Linked r h op fn)
    (json : op ≠ .standard .toJSON) (hint : op ≠ .standard .toPrimitive)
    (bad : (∀ o, recv ≠ .object o) ∨
      ∃ o c, recv = .object o ∧ h.objects o = some c ∧ c.dateValue = none) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
      ∃ id, h.objects id = none ∧
        final = h.set id (errorCell (r.errorProto (.native .typeError))) ∧
        out = .error (.thrown (.object id)) := by
  obtain ⟨next,eq⟩ := guarded json hint dispatch r recv args
  have fail (m ans) :
      action dispatch r recv args op (enter h r fn) m ans ↔
        failure .typeError (enter h r fn) m ans := by
    rw [eq]
    rcases bad with prim|⟨obj,cell,rfl,live,no⟩
    · cases recv <;> first | exact False.elim (prim _ rfl) | simp [verify,followed_failure]
    · exact wrong (h := enter h r fn) live no
  exact link.fault fail

theorem Installed.prototype_rejects (ok : Installed r h alias getter setter)
    (on : op.enabled getter setter)
    (json : op ≠ .standard .toJSON) (hint : op ≠ .standard .toPrimitive) :
    Runs dispatch h (Program.bind (get r.dateProto (toKey r op.prop))
      (fun f => call f (.object r.dateProto) args)) final out ↔
      ∃ id, h.objects id = none ∧
        final = h.set id (errorCell (r.errorProto (.native .typeError))) ∧
        out = .error (.thrown (.object id)) := by
  obtain ⟨p,live,_,_,bad,_⟩ := ok.object
  obtain ⟨fn,found,link,_⟩ := ok.select (initial := initial) (opts := opts) (host := host)
    (policy := policy) op on
  exact found.bind_iff.trans (link.type_error json hint (.inr ⟨_,_,rfl,live,bad⟩))

theorem Linked.invalid_iso (link : Linked r h (.standard .toISOString) fn)
    (live : h.objects o = some c) (slot : c.dateValue = some .nan) :
    Runs dispatch h (call (.object fn) (.object o) args) final out ↔
      ∃ id, h.objects id = none ∧
        final = h.set id (errorCell (r.errorProto (.native .rangeError))) ∧
        out = .error (.thrown (.object id)) := by
  have fail (m ans) :
      action dispatch r (.object o) args (.standard .toISOString) (enter h r fn) m ans ↔
        failure .rangeError (enter h r fn) m ans := by
    rw [action,snapshot (h := enter h r fn) live slot]
    rfl
  exact link.fault fail


/-- With exactly one Number argument conversion cannot have effects.
A missing named-zone predecessor prevents *any* finite completion,
whereas a wall reading of NaN actually writes NaN. -/
theorem Linked.numeric_set (link : Linked r h (DateAudit.setter localMode field) fn)
    (live : h.objects o = some c) (slot : c.dateValue = some old) (n : Number) :
    Runs dispatch h (call (.object fn) (.object o) [.number n]) final out ↔
      match update r old localMode field ⟨n,none,none,none⟩ with
      | .skip => final = h ∧ out = .ok (.number .nan)
      | .change raw =>
        final = h.set o {c with dateValue := some (Date.timeClip raw)} ∧
        out = .ok (.number (Date.timeClip raw))
      | .missing => False := by
  have input : inputs dispatch r field [.number n] = success ⟨n,none,none,none⟩ := by
    rw [← run_inputs]
    cases field <;> exact run_done _
  have step (m ans) : action dispatch r (.object o) [.number n] (DateAudit.setter localMode field)
      (enter h r fn) m ans ↔
      (update r old localMode field ⟨n,none,none,none⟩).effect o (enter h r fn) m ans := by
    have choose : action dispatch r (.object o) [.number n] (DateAudit.setter localMode field)
        (enter h r fn) m ans ↔
        (if localMode then setLocal dispatch r o old field [.number n]
        else setUTC dispatch r o old field [.number n]) (enter h r fn) m ans := by
      cases localMode <;> exact snapshot (h := enter h r fn) live slot
    rw [choose,update_eq,input,followed_success]
  rw [link.action_iff]
  unfold MathAudit.Public
  cases change : update r old localMode field ⟨n,none,none,none⟩ with
  | missing =>
    cases out <;> simp only [step,change,Update.effect,unavailable] <;> simp
  | skip =>
    cases out <;> simp only [step,change,Update.effect,success]
    · simp
    · constructor
      · rintro ⟨m,done,rfl,eq⟩; exact ⟨done,eq⟩
      · rintro ⟨done,eq⟩; exact ⟨enter h r fn,done,rfl,eq⟩
  | change raw =>
    have has : (enter h r fn).objects o = some c := live
    cases out <;> simp only [step,change,Update.effect,store,has,Option.some.injEq]
    · simp
    · constructor
      · rintro ⟨m,done,cell,rfl,rfl,eq⟩; exact ⟨done,eq⟩
      · rintro ⟨rfl,eq⟩; exact ⟨_,rfl,c,rfl,rfl,eq⟩

end Ecma262.Runtime.DateAudit
