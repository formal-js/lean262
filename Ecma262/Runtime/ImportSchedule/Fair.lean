module

public import Ecma262.Runtime.DynamicImport

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportSchedule

/-- On even ticks the graph queue has priority. If the preferred queue is
empty, the other queue is serviced immediately. Selection never consults
the payload and the only selectable index is zero. -/
def graphTurn : Nat → Bool
  | 0 => true
  | n+1 => !(graphTurn n)

def choose (graphFirst : Bool) (h : Heap) : Option Position :=
  if 0 < h.loadRequests.length then
    if graphFirst || !(0 < h.dynamicRequests.length) then some (.graph 0)
    else some (.dynamic 0)
  else if 0 < h.dynamicRequests.length then some (.dynamic 0)
  else none

def selected (heaps : Nat → Heap) (n : Nat) := choose (graphTurn n) (heaps n)

theorem choose_graph {h : Heap} {t : Bool} (picked : choose t h = some (.graph i)) :
    i = 0 ∧ 0 < h.loadRequests.length := by
  unfold choose at picked
  split at picked <;> split at picked <;> cases picked
  exact ⟨rfl,by assumption⟩

theorem choose_dynamic {h : Heap} {t : Bool} (picked : choose t h = some (.dynamic i)) :
    i = 0 ∧ 0 < h.dynamicRequests.length := by
  unfold choose at picked
  split at picked <;> split at picked <;> cases picked
  · exact ⟨rfl,by simp_all [List.length_pos_iff]⟩
  · exact ⟨rfl,by assumption⟩

theorem choose_none {h : Heap} {t : Bool} :
    choose t h = none ↔ h.loadRequests = [] ∧ h.dynamicRequests = [] := by
  unfold choose
  split <;> split <;> simp_all [List.length_pos_iff]

/-- A completed callback may extend either queue with any finite suffix.
An idle tick may also introduce new requests. -/
structure Preserves (before after : Heap) (pick : Option Position) : Prop where
  graph : (match pick with
    | some (.graph i) => before.loadRequests.eraseIdx i
    | _ => before.loadRequests) <+: after.loadRequests
  dynamic : (match pick with
    | some (.dynamic i) => before.dynamicRequests.eraseIdx i
    | _ => before.dynamicRequests) <+: after.dynamicRequests

def Position.request (h : Heap) : Position → Option (LoadRequest ⊕ DynamicLoadRequest)
  | .graph i => (h.loadRequests[i]?).map Sum.inl
  | .dynamic i => (h.dynamicRequests[i]?).map Sum.inr

/-- Maximum remaining number of *earlier* ticks. -/
def rank (preferGraph : Bool) : Position → Nat
  | .graph i => 2*i + if preferGraph then 0 else 1
  | .dynamic i => 2*i + if preferGraph then 1 else 0

private theorem keep {xs ys : List α} {i : Nat} (pre : xs <+: ys) (ok : i < xs.length) :
    i < ys.length ∧ ys[i]? = xs[i]? := by
  obtain ⟨zs,rfl⟩ := pre
  exact ⟨by simp; omega,List.getElem?_append_left ok⟩

private theorem shift {xs ys : List α} {i : Nat} (pre : xs.eraseIdx 0 <+: ys)
    (ok : i+1 < xs.length) : i < ys.length ∧ ys[i]? = xs[i+1]? := by
  have hi : i < (xs.eraseIdx 0).length := by rw [List.length_eraseIdx];split <;> omega
  simpa only [List.getElem?_eraseIdx_of_ge (Nat.zero_le i)] using keep pre hi

theorem advance {h f : Heap} {t : Bool} {p : Position}
    (frame : Preserves h f (choose t h)) (pending : p.present h)
    (other : choose t h ≠ some p) :
    let q := p.next (choose t h)
    q.present f ∧ q.request f = p.request h ∧ rank (!t) q < rank t p := by
  cases p with
  | graph i =>
    change i < h.loadRequests.length at pending
    by_cases service : t || !(0 < h.dynamicRequests.length)
    · have chosen : choose t h = some (.graph 0) := by unfold choose; rw [ite_eq_left (by omega),ite_eq_left service]
      rw [chosen] at frame other ⊢
      cases i with
      | zero => contradiction
      | succ i =>
        obtain ⟨ok,same⟩ := shift frame.graph pending
        refine ⟨ok,congrArg (Option.map Sum.inl) same,?_⟩
        cases t <;> simp [Position.next,rank] <;> omega
    · have chosen : choose t h = some (.dynamic 0) := by
        unfold choose; rw [ite_eq_left (by omega),ite_eq_right service]
      rw [chosen] at frame ⊢
      obtain ⟨ok,same⟩ := keep frame.graph pending
      refine ⟨ok,congrArg (Option.map Sum.inl) same,?_⟩
      cases t <;> simp_all [Position.next,rank]
  | dynamic i =>
    change i < h.dynamicRequests.length at pending
    by_cases service : 0 < h.loadRequests.length ∧ t = true
    · have chosen : choose t h = some (.graph 0) := by simp [choose,service.1,service.2]
      rw [chosen] at frame ⊢
      obtain ⟨ok,same⟩ := keep frame.dynamic pending
      refine ⟨ok,congrArg (Option.map Sum.inr) same,?_⟩
      simp [Position.next,rank,service.2]
    · have chosen : choose t h = some (.dynamic 0) := by
        unfold choose
        have length : 0 < h.dynamicRequests.length := by omega
        split <;> simp_all
      rw [chosen] at frame other ⊢
      cases i with
      | zero => contradiction
      | succ i =>
        obtain ⟨ok,same⟩ := shift frame.dynamic pending
        refine ⟨ok,congrArg (Option.map Sum.inr) same,?_⟩
        cases t <;> simp [Position.next,rank] <;> omega

/-- The witness tracks a position, not just an equal payload. A duplicate
ahead of the tracked request must also be serviced. -/
inductive Wait (heaps : Nat → Heap) : Nat → Position → Nat → Prop where
  | now (yes : selected heaps n = some p) : Wait heaps n p 0
  | later (other : selected heaps n ≠ some p)
      (same : (p.next (selected heaps n)).request (heaps (n+1)) = p.request (heaps n))
      (more : Wait heaps (n+1) (p.next (selected heaps n)) k) : Wait heaps n p (k+1)

theorem Wait.completed {hs : Nat → Heap} {n k : Nat} {p : Position}
    (w : Wait hs n p k) : Completed (selected hs) n p := by
  induction w with
  | now yes => exact .now yes
  | later other _ _ ih => exact .later other ih

theorem Wait.delivery {hs : Nat → Heap} {n k : Nat} {p : Position} (w : Wait hs n p k) :
    ∃ q, selected hs (n+k) = some q ∧ q.request (hs (n+k)) = p.request (hs n) := by
  induction w with
  | now yes => exact ⟨_,yes,rfl⟩
  | @later n p k _ same _ ih =>
    rw [show n+(k+1) = n+1+k by omega]
    obtain ⟨q,yes,e⟩ := ih
    exact ⟨q,yes,e.trans same⟩

/-- Every pending position, at every time, is reached within at most
2*(index+1) ticks. No bound on newly appended requests is needed. -/
theorem bounded {hs : Nat → Heap} (frames : ∀ n, Preserves (hs n) (hs (n+1)) (selected hs n))
    (n : Nat) (p : Position) (pending : p.present (hs n)) :
    ∃ k, k ≤ rank (graphTurn n) p ∧ Wait hs n p k := by
  by_cases yes : selected hs n = some p
  · exact ⟨0,Nat.zero_le _,.now yes⟩
  · obtain ⟨ok,same,less⟩ := advance (frames n) pending yes
    obtain ⟨k,le,w⟩ := bounded frames (n+1) (p.next (selected hs n)) ok
    exact ⟨k+1,Nat.lt_of_le_of_lt le less,.later yes same w⟩
termination_by rank (graphTurn n) p
decreasing_by exact less

theorem fair {δ : Dispatch} {hs : Nat → Heap}
    (frames : ∀ n, Preserves (hs n) (hs (n+1)) (selected hs n))
    (runs : ∀ n p, selected hs n = some p → callback δ (hs n) (hs (n+1)) p) :
    Contract δ hs (selected hs) where
  finishes n p yes := by
    refine ⟨?_,runs n p yes⟩
    cases p with
    | graph i => obtain ⟨rfl,live⟩ := choose_graph yes; exact live
    | dynamic i => obtain ⟨rfl,live⟩ := choose_dynamic yes; exact live
  graph n := (frames n).graph
  dynamic n := (frames n).dynamic
  eventual n p live := by
    obtain ⟨_,_,w⟩ := bounded frames n p live
    exact w.completed

/-- The bound is exact under uninterrupted contention from the other
queue. This concerns the tracked index even when all payloads coincide. -/
theorem Wait.saturated {hs : Nat → Heap} {n k : Nat} {p : Position}
    (busy : ∀ t, 0 < (hs t).loadRequests.length ∧ 0 < (hs t).dynamicRequests.length)
    (w : Wait hs n p k) : k = rank (graphTurn n) p := by
  have pick (t : Nat) : selected hs t =
      some (if graphTurn t then .graph 0 else .dynamic 0) := by
    obtain ⟨g,d⟩ := busy t
    cases turn : graphTurn t <;> simp [selected,choose,g,d,turn]
  induction w with
  | @now t q yes =>
    rw [pick] at yes
    cases turn : graphTurn t <;> simp [turn] at yes <;> subst q <;> rfl
  | @later t q k other _ _ ih =>
    rw [pick] at other ih
    rw [ih,graphTurn]
    cases q <;> cases turn : graphTurn t <;>
      simp [turn,Position.next,rank] at other ⊢ <;> split <;> omega

end Ecma262.Runtime.ImportSchedule
