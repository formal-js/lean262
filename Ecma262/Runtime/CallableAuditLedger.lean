module

public import Ecma262.Runtime.CallableAuditCalls

@[expose] public section

namespace Ecma262.Runtime.CallableAudit
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy

/-- The callback branch is used only when the selected getter or
setter actually exists. Otherwise the direct data/undefined case of
Inherited.Scope applies. -/
inductive Access (r : Realm) (δ : Dispatch) (h : Heap) (i : ObjectId) :
    {α : Type} → Method α → Prop where
  | read {k : Key} {fn : ObjectId} {s : Accessor} {e b : Bool} {recv : Value}
      (path : Path δ h k i (some ⟨.accessor (some fn) s,e,b⟩))
      (cb : Callback r δ h fn recv []) : Access r δ h i (.get k recv)
  | write {k : Key} {fn : ObjectId} {g : Accessor} {e b : Bool} {recv v : Value}
      (path : Path δ h k i (some ⟨.accessor g (some fn),e,b⟩))
      (cb : Callback r δ h fn recv [v]) : Access r δ h i (.set k v recv)

variable {m : Method α} {out : Outcome α} {history : Invariants.History} {p : Property}

theorem Access.effect (access : Access r δ h i m)
    (exec : realized r δ ⟨h,f,.answer i m out⟩) :
    Inherited.Change h f ∧ Callable.Published out := by
  cases access with
  | read path cb => exact cb.run _ _ ((get_iff path cb.active).mp exec)
  | write path cb =>
    obtain ⟨result,call,rfl⟩ := (set_iff path cb.active).mp exec
    obtain ⟨effect,valid⟩ := cb.run _ _ call
    exact ⟨effect,by cases result <;> first | trivial | rename_i err;cases err <;> exact valid⟩

/-- A frozen descriptor of this same key cannot have changed into an
accessor from data storage, and must still name the same callback. -/
theorem remembered (path : Path δ h k i (some ⟨.accessor g s,e,b⟩))
    (found : h.objects i = some c) (rec : Records history c.base)
    (old : (k,p) ∈ history.stable) : p.fields = .accessor g s := by
  obtain ⟨fixed,q,own,ok⟩ := rec.stable _ _ old
  have eq := Option.some.inj (path.first found own)
  subst q
  rcases (locked fixed ok).2 with ⟨_,data⟩|rfl
  · simp [Descriptor.allowed,data,fixed] at ok
  rfl

theorem Access.legal (access : Access r δ h i m) (found : h.objects i = some c)
    (rec : Records history c.base) (x : α) (old : (k,p) ∈ history.stable) :
    respectsProperty k p m x = true := by
  cases access with
  | @read j fn s e b recv path cb =>
    by_cases same : j = k
    · subst j
      have shape := remembered path found rec old
      rcases p with ⟨fields,_,_|_⟩ <;> cases shape <;> simp [respectsProperty,Proxy.validGet]
    simp [respectsProperty,same]
  | @write j fn g e b recv v path cb =>
    by_cases same : j = k
    · subst j
      have shape := remembered path found rec old
      rcases p with ⟨fields,_,_|_⟩ <;> cases shape <;> simp [respectsProperty,Proxy.validSet]
    simp [respectsProperty,same]

theorem Access.accepts (access : Access r δ h i m) (found : h.objects i = some c)
    (rec : Records history c.base) (ok : Callable.Published out) : history.accepts m out = true := by
  have ess : essential m = true := by cases access <;> rfl
  cases out with
  | ok x =>
    have normal : history.normalOK m x = true := by cases access <;> rfl
    simp only [History.accepts,ess,normal,Bool.true_and,List.all_eq_true]
    rintro ⟨k,p⟩ old
    exact access.legal found rec x old
  | error err =>
    cases err <;> first | contradiction | simp [History.accepts,ess]

theorem Access.unchanged (access : Access r δ h i m) (seen : Ledger) (out : Outcome α) :
    advance seen (.answer i m out) = seen := by
  cases out with
  | error => rfl
  | ok =>
    funext j
    simp only [advance]
    split
    · subst j;cases access <;> rfl
    rfl

theorem Access.checked (access : Access r D h i m) (mem : P i)
    (z : Targets opts P h) (ledger : Tracked P seen h)
    (exec : realized r D ⟨h,f,.answer i m out⟩) :
    Inherited.Checked P D seen ⟨h,f,.answer i m out⟩ := by
  obtain ⟨_,⟨u,live,available⟩,_⟩ := exec.1
  obtain ⟨eff,ok⟩ := access.effect exec
  have kind := (z.atObject mem live).1
  refine ⟨eff,access.accepts live (ledger.live live) ok,?_,
    ⟨⟨_,live,available,kind.calls⟩,?_⟩,?_,?_⟩
  · cases access <;> rfl
  · cases out with
    | ok => cases access <;> exact ⟨True.intro,fun _ => True.intro⟩
    | error err => cases err <;> first | contradiction | trivial
  · rw [access.unchanged];exact eff.retain ledger
  intro t c k _ _ _
  cases access <;> trivial

end Ecma262.Runtime.CallableAudit
