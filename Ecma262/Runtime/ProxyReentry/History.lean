module

public import Ecma262.Runtime.ProxyReentry.Agreement
public import Ecma262.Runtime.BufferConstructors.Creation

@[expose] public section

namespace Ecma262.Runtime.ProxyReentry
open ReferenceRecords ProxyAudit
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Invariants InvariantAudit
variable {act : Response} {h i f : Heap} {s : Invariants.History} {a : Trap} {t u : ObjectId}
  {v : Value} {k j : Key} {old : Option Property} {p b : Property} {m : Method α} {x : α}

variable {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {id : ObjectId} {name : Key} {action : Trap → Program α} {seen : Ledger} {δ : Dispatch}
local notation "D" => ecmaDispatch r opts host policy

/-- This implication can also be used backwards. A normal answer that
violates a commitment requires a conflicting saved-target observation
in every derivation, regardless of arbitrary reentrant code in the trap. -/
theorem Path.agrees {es : List Event} (c : Coherent s)
    (path : Path act (order r t u name m) h f (.ok x) es)
    (facts : ∀ e ∈ es, respects s e) : Fits s m x :=
  normal_fits c (bound path facts)

theorem conflicting (c : Coherent s) (active : Active h id t u)
    (row : table m = some (name,action))
    (run : Runs D h (invoke id m) f (.ok x)) (bad : s.accepts m (.ok x) = false) :
    ∃ es, Path (execute D) (order (current h r) t u name m) h f (.ok x) es ∧
      ∃ e ∈ es, e.real (execute D) ∧ ¬respects s e := by
  obtain ⟨es,path⟩ := (paths active row).mp run
  refine ⟨es,path,?_⟩
  apply Classical.byContradiction; intro no
  have all : ∀ e ∈ es, respects s e := by
    intro e mem
    apply Classical.byContradiction; intro viol
    exact no ⟨e,mem,path.events e mem,viol⟩
  have good := (fits_iff (m := m) (by rw [← total,row];rfl)).mp (path.agrees c all)
  rw [good] at bad
  contradiction

/-- For an arbitrary actual (possibly exotic) target, only returning
target operations on this invocation's path supply premises. In
particular an exception does not incur obligations on later queries. -/
def Supports (r : Realm) (δ : Dispatch) (seen : Ledger) (step : Invocation) : Prop :=
  match step.event with
  | .answer p m (.ok x) => ∃ t u name action, Active step.before p t u ∧
      table m = some (name,action) ∧
      ∀ es, Path (execute δ) (order (current step.before r) t u name m) step.before step.after (.ok x) es →
        ∀ e ∈ es, respects (seen p) e
  | .answer _ _ (.error (.thrown _)) => True
  | _ => False

def Sequence (r : Realm) (δ : Dispatch) : Ledger → List Invocation → Prop
  | _,[] => True
  | ledger,step :: rest =>
    Supports r δ ledger step ∧ Sequence r δ (advance ledger step.event) rest

def Sound (seen : Ledger) := ∀ id, Coherent (seen id)

theorem Sound.next (known : Sound seen) (event : Observation) : Sound (advance seen event) := by
  intro id
  obtain ⟨t,m,out⟩ := event
  cases out with
  | ok x =>
    simp only [advance]
    split
    · exact (known _).learn m x
    exact known _
  | error => exact known _

theorem single {step : Invocation} (known : Sound seen)
    (exec : realized r D step) (hyp : Supports r D seen step) : accepts seen step.event = true := by
  obtain ⟨h,f,⟨p,m,out⟩⟩ := step
  obtain ⟨⟨ess,_,body⟩,_⟩ := exec
  change (seen p).accepts m out = true
  cases out with
  | ok x =>
    obtain ⟨_,_,_,_,active,row,more⟩ := hyp
    obtain ⟨es,path⟩ := (paths active row).mp (BufferConstructors.exposed_ok.mp body)
    exact (fits_iff ess).mp (path.agrees (known _) (more _ path))
  | error err =>
    cases err <;> first | exact False.elim hyp | simp [Invariants.History.accepts,ess]

/-- Arbitrarily long sequences of real runs, with arbitrary changes to
user objects, across all thirteen methods. This proves the finite answer
ledger, distinct from the separate modal obligations in boundary. -/
theorem checkFrom {trace : List Invocation} (known : Sound seen)
    (exec : Trace r D (fun _ => False) h trace f) (hyp : Sequence r D seen trace) :
    Invariants.checkFrom seen (trace.map Invocation.event) = true := by
  induction exec generalizing seen with
  | nil => rfl
  | cons run _ ih =>
    exact Bool.and_eq_true_iff.mpr ⟨single known (run.resolve_right id) hyp.1,ih (known.next _) hyp.2⟩

theorem history {trace : List Invocation}
    (exec : Trace r D (fun _ => False) h trace f) (hyp : Sequence r D Invariants.initial trace) :
    Invariants.check (trace.map Invocation.event) = true :=
  checkFrom (fun _ => initial) exec hyp

end Ecma262.Runtime.ProxyReentry
