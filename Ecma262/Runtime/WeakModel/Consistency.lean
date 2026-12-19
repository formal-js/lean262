module

public import Ecma262.Runtime.WeakModel

@[expose] public section

namespace Ecma262.Runtime.WeakModel
open WeakProcessing

variable {Q : Type u} {p : Continuation Q} {w : World} {xs ys : Targets}
  {a : Nat} {o : ObjectId} {v : Value} {c : Cell}

/-- Hypothetical masking is a property of a *set*. In particular a
control transfer depending on the returned value cannot detect the
order or multiplicity of the list used to represent the set. -/
theorem prototype_ext (same : ∀ u, u ∈ xs ↔ u ∈ ys) :
    prototypeDeref xs = prototypeDeref ys := by
  have eq : hypotheticalDeref xs = hypotheticalDeref ys := by
    funext slot
    cases slot with
    | none => rfl
    | some u => simp [hypotheticalDeref,same u]
  unfold prototypeDeref
  rw [eq]

theorem hypothetical_ext (same : ∀ u, u ∈ xs ↔ u ∈ ys) (t : FutureTrace Q) :
    Hypothetical p w xs t ↔ Hypothetical p w ys t := by
  suffices eq : ∀ n, Advances p xs t n = Advances p ys t n by
    exact ⟨fun h => ⟨h.start,h.same,fun i => (eq i) ▸ h.steps i,h.admissible⟩,
      fun h => ⟨h.start,h.same,fun i => (eq i).symm ▸ h.steps i,h.admissible⟩⟩
  intro n
  unfold Advances
  cases t.action n with
  | none => rfl
  | some op =>
    have localSet : ∀ u, u ∈ p.names.targets op.agent xs ↔ u ∈ p.names.targets op.agent ys :=
      fun u => by rw [Names.mem_targets,Names.mem_targets,same]
    have dispatch : obliviousDispatch (p.dispatch op.agent) (p.names.targets op.agent xs) =
        obliviousDispatch (p.dispatch op.agent) (p.names.targets op.agent ys) := by
      unfold obliviousDispatch
      have eq : (fun v => decide (v ∈ p.names.targets op.agent xs)) =
          (fun v => decide (v ∈ p.names.targets op.agent ys)) := by
        funext v
        simp only [localSet]
      rw [eq]
    have action : op.action.program (p.names.targets op.agent xs) =
        op.action.program (p.names.targets op.agent ys) := by
      cases op.action <;> simp only [Action.program,prototype_ext localSet]
    dsimp only
    rw [dispatch,action]

theorem live_ext (same : ∀ u, u ∈ xs ↔ u ∈ ys) : Live p w xs ↔ Live p w ys := by
  unfold Live
  simp only [hypothetical_ext same,same]

/-- The exact boundary of the permission to choose a set, independently
of any policy deciding which eligible cleanups to enqueue. In the reverse
direction the witness requests no jobs, as the algorithm permits. -/
theorem individually_iff :
    IndividuallyLive p w v ↔ ∀ s : Sweep p w, v ∉ s.targets := by
  refine ⟨fun live s mem => s.dead (live _ s.allowed mem),?_⟩
  intro safe xs ids mem
  apply Classical.byContradiction
  intro dead
  have enumerate (items : Targets) : ∃ ys : Targets, ys.Nodup ∧ ∀ u, u ∈ ys ↔ u ∈ items := by
    induction items with
    | nil => exact ⟨[],by simp⟩
    | cons item items ih =>
      obtain ⟨ys,unique,same⟩ := ih
      by_cases mem : item ∈ ys
      · refine ⟨ys,unique,fun u => ?_⟩
        rw [List.mem_cons,←same]
        exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ mem) id⟩
      · exact ⟨item::ys,List.nodup_cons.mpr ⟨mem,unique⟩,by simp [same]⟩
  obtain ⟨ys,unique,same⟩ := enumerate xs
  let s : Sweep p w := {
    targets := ys
    distinct := unique
    allowed := fun u hu => ids _ ((same u).mp hu)
    dead := fun h => dead ((live_ext same).mp h)
    requests := fun _ => []
    registrations := by simp [eligible] }
  exact safe s ((same v).mpr mem)

theorem ref_after (s : Sweep p w) (posted : Nat → Requests)
    (atObj : (w a).objects o = some c)
    (ref : c.weakRefTarget = some (some v)) :
    ∃ d, (s.clear posted a).objects o = some d ∧
      d.weakRefTarget = some (if p.names.name a v ∈ s.targets then none else some v) := by
  refine ⟨clearCell (p.names.targets a s.targets) c,by simp [Sweep.clear,clearHeap,atObj],?_⟩
  by_cases mem : p.names.name a v ∈ s.targets <;>
    simp [clearCell,ref,clearTarget,Option.filter,Names.mem_targets,mem]

theorem registry_after (s : Sweep p w) (posted : Nat → Requests)
    {reg : FinalizationSlots} {cell : FinalizationCell} {i : Nat}
    (atObj : (w a).objects o = some c)
    (slot : c.finalization = some reg) (atCell : reg.cells[i]? = some cell)
    (target : cell.target = some v) :
    ∃ d new, (s.clear posted a).objects o = some d ∧
      d.finalization = some new ∧ new.callback = reg.callback ∧
      new.cells.length = reg.cells.length ∧
      new.cells[i]? = some {cell with target := if p.names.name a v ∈ s.targets then none else some v} := by
  refine ⟨clearCell (p.names.targets a s.targets) c,clearRegistry (p.names.targets a s.targets) reg,by simp [Sweep.clear,clearHeap,atObj],
    by simp [clearCell,slot],rfl,by simp [clearRegistry],?_⟩
  by_cases mem : p.names.name a v ∈ s.targets <;>
    simp [clearRegistry,atCell,target,clearTarget,Option.filter,Names.mem_targets,mem]

/-- Preservation in every permitted sweep is both necessary and
sufficient for *individual* liveness. A live singleton is insufficient. -/
theorem ref_iff (atObj : (w a).objects o = some c)
    (ref : c.weakRefTarget = some (some v)) :
    IndividuallyLive p w (p.names.name a v) ↔
      ∀ s : Sweep p w, ∃ d, (s.clear s.requests a).objects o = some d ∧
        d.weakRefTarget = some (some v) := by
  rw [individually_iff]
  apply forall_congr'
  intro s
  obtain ⟨d,obj,slot⟩ := ref_after s s.requests atObj ref
  by_cases mem : p.names.name a v ∈ s.targets <;> simp [obj,slot,mem]

theorem registration_iff {reg : FinalizationSlots} {cell : FinalizationCell} {i : Nat}
    (atObj : (w a).objects o = some c)
    (slot : c.finalization = some reg) (atCell : reg.cells[i]? = some cell)
    (target : cell.target = some v) :
    IndividuallyLive p w (p.names.name a v) ↔
      ∀ s : Sweep p w, targetOf (s.clear s.requests a) (o,i) = some v := by
  rw [individually_iff]
  apply forall_congr'
  intro s
  obtain ⟨d,new,obj,newSlot,_,_,entry⟩ :=
    registry_after s s.requests atObj slot atCell target
  by_cases mem : p.names.name a v ∈ s.targets <;>
    simp [targetOf,obj,newSlot,entry,mem]

/-- An actual request is evidence against individual liveness, but
the converse need not hold because scheduling is optional. -/
theorem Sweep.request_not_live (s : Sweep p w) {i : Nat} (job : (o,i) ∈ s.requests a)
    (target : targetOf (w a) (o,i) = some v) :
    ¬IndividuallyLive p w (p.names.name a v) := by
  obtain ⟨c,reg,cell,u,obj,slot,atCell,hit,mem⟩ := (s.registrations a).2 o i job
  simp [targetOf,obj,slot,atCell,hit] at target
  subst v
  exact fun live => individually_iff.mp live s (p.names.mem_targets.mp mem)

end Ecma262.Runtime.WeakModel
