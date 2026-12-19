module

public import Ecma262.Runtime.CallableAuditLedger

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

/-- In addition to the full set of operations from Inherited.Scope,
one can now run a present accessor, directly or through prototypes. -/
def Scope (P : ObjectId → Prop) (r : Realm) (δ : Dispatch) (step : Invocation) : Prop :=
  Inherited.Scope P δ step ∨ match step.event with
    | .answer i m _ => P i ∧ Access r δ step.before i m

theorem checked (step : Invocation) (exec : realized r D step)
    (safe : Scope P r D step) (z : Targets opts P step.before)
    (ledger : Tracked P seen step.before) : Inherited.Checked P D seen step := by
  rcases safe with old|added
  · exact Inherited.checked step exec old z ledger
  obtain ⟨_,_,ev⟩ := step
  cases ev with
  | answer =>
    obtain ⟨mem,access⟩ := added
    exact access.checked mem z ledger exec

/-- Besides the obligations on every actual event, return the ledger
at the final heap so that new segments can be concatenated. -/
theorem histories {trace : List Invocation}
    (run : Trace r D (fun _ => False) h trace f)
    (safe : ∀ step ∈ trace, Scope P r D step)
    (z : Targets opts P h) (ledger : Tracked P seen h) :
    Inherited.Result D seen h trace f ∧
      Tracked P ((trace.map Invocation.event).foldl advance seen) f := by
  induction run generalizing seen with
  | nil =>
    refine ⟨⟨⟨rfl,True.intro⟩,rfl,True.intro,.refl _,?_,?_⟩,ledger⟩ <;> simp
  | @cons step tail finish executed _ ih =>
    have first := CallableAudit.checked step (executed.resolve_right id) (safe _ (.head _)) z ledger
    obtain ⟨rest,known⟩ := ih (fun _ mem => safe _ (.tail _ mem)) (first.change.targets z) first.known
    have earlier : ∀ i u k, step.before.objects i = some u → u.base.extensible = false →
        u.base.own k = none → ∀ later ∈ step :: tail, missingOK i k later.event := by
      intro i u k live closed miss later mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact first.earlier i u k live closed miss
      obtain ⟨base,p,pr,_⟩ := first.change _ _ live
      obtain ⟨q,_,g⟩ := pr.closed closed
      exact rest.earlier _ _ _ p q (g _ miss) _ mem
    refine ⟨⟨⟨?_,first.bound,rest.check.2⟩,?_,⟨?_,rest.absent⟩,
      first.change.trans rest.move,?_,earlier⟩,known⟩
    · exact Bool.and_eq_true_iff.mpr ⟨first.accept,rest.check.1⟩
    · exact Bool.and_eq_true_iff.mpr ⟨first.suggest,rest.recommended⟩
    · intro i k closed miss
      obtain ⟨u,live⟩ := reports_live miss.1
      have kind := (z.atObject (ledger.closed closed) live).1
      exact earlier _ _ _ live ((ledger.live live).closed closed) ((Callable.absent_iff kind live _).mp miss)
    intro event mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact first.change.forward
    exact rest.forward _ mem

theorem ecma_histories {trace : List Invocation}
    (run : Trace r D (fun _ => False) h trace f)
    (safe : ∀ step ∈ trace, Scope P r D step) (z : Targets opts P h) :
    Inherited.Result D initial h trace f ∧
      ∀ t u, P t → f.objects t = some u → MethodTable r opts D f t u (fun _ => False) := by
  have ok := (CallableAudit.histories run safe z (seen := initial) (fun _ => .inl rfl)).1
  exact ⟨ok,fun _ _ mem live => Callable.table live ((ok.move.targets z).atObject mem live).1⟩

/-- A history of internal operations during an accessor's evaluation
can itself justify its frame, rather than imposing a read-only body.
Its own callbacks may reenter. The intermediate ledger is local to the
given history, whereas the surrounding observations remain tracked. -/
theorem Callback.from_trace {args : List Value} (active : callable h (some fn))
    (z : Targets opts P h)
    (body : ∀ f out, realized r D (application h f fn recv args out) →
      Callable.Published out ∧ ∃ trace, Trace r D (fun _ => False) h trace f ∧
        ∀ step ∈ trace, Scope P r D step) :
    Callback r D h fn recv args := by
  refine ⟨active,?_⟩
  intro f out exec
  obtain ⟨ok,_,trace,safe⟩ := body f out exec
  exact ⟨(CallableAudit.ecma_histories trace safe z).1.move,ok⟩

end Ecma262.Runtime.CallableAudit
