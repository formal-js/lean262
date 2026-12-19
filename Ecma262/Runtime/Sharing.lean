module

public import Ecma262.Runtime.Sharing.Construction
public import Ecma262.Runtime.Sharing.Standard
public import Ecma262.Runtime.Sharing.Visibility
public import Ecma262.Runtime.Sharing.Order

@[expose] public section

namespace Ecma262.Runtime.Sharing
open Memory

/-- The only write not superseded before a one-byte read determines
the byte. There are no hypotheses on candidate read values, memory
order, or the number of superseded writes. -/
theorem forced_byte {E : Type} {y : Execution E} (v : y.Valid)
    {rd wr : E} {r : Region} {o : Order} {t : Bool} {b : Fin 256}
    (reads : (y.event rd).reads) (range : (y.event rd).region = some r)
    (one : r.size = 1) (write : y.event wr = .write r o t [b])
    (orderedWrite : y.hb wr rd)
    (latest : ∀ w s, (y.event w).writes → (y.event w).region = some s →
       s.contains r.start → w = wr ∨ y.hb w wr) :
    y.sources rd = [wr] ∧ y.chosen rd = [b] := by
  obtain ⟨size,_,src⟩ := v.sourcesOk rd r reads range
  obtain ⟨w,eq⟩ := List.length_eq_one_iff.mp (size.trans one)
  have hit : (y.sources rd)[0]? = some w := by rw [eq]; rfl
  obtain ⟨wrote,s,dest,cover⟩ := src _ _ hit
  have same : w = wr := by
    rcases latest w s wrote dest cover with same|old
    · exact same
    exact False.elim ((v.coherence rd r 0 w reads range hit).2
      ⟨wr,r,by rw [write]; trivial,by rw [write]; rfl,
        by unfold Region.contains; omega,old,orderedWrite⟩)
  subst w
  obtain ⟨_,_,reg,comp⟩ := v.chosenOk rd reads
  rw [range] at reg
  cases reg
  rw [eq] at comp
  refine ⟨eq,?_⟩
  generalize y.chosen rd = val at *
  cases comp with
  | write hw atByte rest =>
    rw [write] at hw
    cases hw
    simp at atByte
    cases rest
    rw [atByte]
  | rmw hw => rw [write] at hw; contradiction

namespace Example
open Occurrence

/-- An execution with these events, agent positions and a handoff is
forced to read 1. The conclusion also holds if there are additional
host edges. No choice of sources or chosen values is fixed in advance. -/
theorem forced {y : Execution Occurrence} (v : y.Valid)
    (events : y.event = event) (agents : y.agent = owner) (positions : y.index = index)
    (sync : y.hostSync send receive) :
    y.sources observed = [written] ∧ y.chosen observed = [1] := by
  have ao {a b} (h : x.agentOrder a b) : y.agentOrder a b := by
    rw [Execution.agentOrder,agents,positions]
    exact h
  have hb := ordered sync (ao (a := written) ⟨rfl,by decide⟩)
    (ao (b := observed) ⟨rfl,by decide⟩)
  apply forced_byte v (r := region) (o := .unordered) (t := true)
    (by rw [events]; trivial) (by rw [events]; rfl) rfl (by rw [events]; rfl) hb
  intro w s h _ _
  rw [events] at h
  cases w <;> try contradiction
  · exact .inr (.edge (.inl (ao ⟨rfl,by decide⟩)))
  · exact .inl rfl

theorem handoff (δ : Dispatch) (r s : Realm) (owns : s.agentSignifier = 1) :
    Runs (dispatch δ 0) (initial r) (producer r) (populated r) (.ok ()) ∧
    Runs (dispatch δ 1) (received s) (consumer s) (after s) (.ok (.number .one)) ∧
    Sharing.Valid x (pair δ r s owns) ∧
    (∀ y : Execution Occurrence, y.Valid → y.event = event → y.agent = owner →
      y.index = index → y.hostSync send receive →
      y.sources observed = [written] ∧ y.chosen observed = [1]) :=
  ⟨produce δ r,consume δ s,joint δ r s owns,fun _ => forced⟩

end Example
end Ecma262.Runtime.Sharing
