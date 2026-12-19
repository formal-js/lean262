module

public import Ecma262.Runtime.ProxyReentry.Ordinary
public import Ecma262.Runtime.ProxyReentry.Observation

@[expose] public section

namespace Ecma262.Runtime.ProxyReentry
open ReferenceRecords ProxyAudit
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Invariants InvariantAudit
variable {act : Response} {h i f : Heap} {s : Invariants.History} {a : Trap} {t u : ObjectId}
  {v : Value} {k j : Key} {old : Option Property} {p b : Property} {m : Method α} {x : α}

open InvariantAudit.Inherited (OrdinaryAt)
variable {δ : Dispatch} {c : Cell} {es : List Event}

def source {α : Type} : Phase α → Option ObjectId
  | .query t _ | .forward t _ => some t
  | _ => none

/-- The target is required to have ordinary property-method dispatch
only at the instant of a target operation. The frozen, absent and
closed facts of the preceding history must hold just then. -/
def Snapshot (δ : Dispatch) (s : Invariants.History) (e : Event) : Prop :=
  ∀ t, source e.phase = some t → ∃ c, OrdinaryAt δ e.before t c ∧ Records s c.base

theorem Snapshot.support {e : Event} (sample : Snapshot δ s e) (actual : e.real (execute δ)) :
    respects s e := by
  obtain ⟨op,h,f,answer⟩ := e
  simp only [respects]
  intro x eq
  change answer = .ok x at eq
  subst answer
  cases op <;> try exact True.intro
  case forward t op =>
    obtain ⟨c,here,facts⟩ := sample t rfl
    exact (ordinary here facts (Conventions.method_iff.mpr actual)).1
  case query t op =>
    obtain ⟨c,here,facts⟩ := sample t rfl
    exact ordinary here facts (Conventions.method_iff.mpr actual)

variable {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {id : ObjectId} {name : Key} {action : Trap → Program α} {seen : Ledger}
local notation "D" => ecmaDispatch r opts host policy

theorem Path.snapshots (c : Coherent s)
    (path : Path (execute δ) (order r t u name m) h f (.ok x) es)
    (snap : ∀ e ∈ es, Snapshot δ s e) : Fits s m x :=
  path.agrees c (fun e mem => (snap e mem).support (path.events e mem))

/-- It suffices to supply the target observations at the actual
intermediate heaps. In particular lookup and conversion may change or
delete properties, revoke the proxy, allocate objects and call setters. -/
theorem snapshots (c : Coherent s) (active : Active h id t u) (row : table m = some (name,action))
    (run : Runs D h (invoke id m) f (.ok x))
    (samples : ∀ es, Path (execute D) (order (current h r) t u name m) h f (.ok x) es →
      ∀ e ∈ es, Snapshot D s e) : s.accepts m (.ok x) = true := by
  obtain ⟨events,path⟩ := (paths active row).mp run
  exact (fits_iff (by rw [← total,row];rfl)).mp (path.snapshots c (samples _ path))

theorem Path.before {plan : Order α} {out : Outcome α} (path : Path act plan h f out es)
    (R : Heap → Heap → Prop) (refl : ∀ a, R a a) (trans : ∀ a b c, R a b → R b c → R a c)
    (step : ∀ e ∈ es, R e.before e.after) : ∀ e ∈ es, R h e.before := by
  induction path with
  | done | fault => simp
  | run =>
    intro e mem
    cases List.mem_singleton.mp mem
    exact refl _
  | next prior _ left right =>
    intro e mem
    rcases List.mem_append.mp mem with front|back
    · exact left (fun e mem => step e (List.mem_append_left _ mem)) e front
    exact trans _ _ _ (prior.preserves R refl trans (fun e mem => step e (List.mem_append_left _ mem)))
      (right (fun e mem => step e (List.mem_append_right _ mem)) e back)
  | stop _ ih => exact ih step

/-- Preservation concerns just one target identity. A phase can
change every other cell and every part of the target not constrained
by the invariant on ordinary state transitions. -/
def Keeps (t : ObjectId) (h f : Heap) : Prop :=
  ∀ c, h.objects t = some c → ∃ z, f.objects t = some z ∧ Preserves c.base z.base

theorem Keeps.refl (t : ObjectId) (h : Heap) : Keeps t h h :=
  fun c found => ⟨c,found,.refl _⟩

theorem Keeps.trans {g : Heap} (first : Keeps t h i) (second : Keeps t i g) : Keeps t h g := by
  intro c found
  obtain ⟨z,live,ok⟩ := first c found
  obtain ⟨w,last,more⟩ := second z live
  exact ⟨w,last,ok.trans more⟩

theorem Path.from_transitions (c : Coherent s)
    (path : Path (execute δ) (order r t u name m) h f (.ok x) es)
    (invariant : ∀ e ∈ es, ∀ j, source e.phase = some j →
      (∃ z, h.objects j = some z ∧ Records s z.base) ∧
      (∃ z, OrdinaryAt δ e.before j z) ∧ ∀ event ∈ es, Keeps j event.before event.after) :
    Fits s m x := by
  apply path.snapshots c
  intro e mem j eq
  obtain ⟨⟨obj,live,rec⟩,⟨cell,here⟩,steps⟩ := invariant e mem j eq
  have keep := path.before (Keeps j) (Keeps.refl j) (fun _ _ _ => Keeps.trans) steps e mem
  obtain ⟨z,found,pres⟩ := keep obj live
  cases Option.some.inj (found.symm.trans here.live)
  exact ⟨_,here,rec.move pres⟩
end Ecma262.Runtime.ProxyReentry
