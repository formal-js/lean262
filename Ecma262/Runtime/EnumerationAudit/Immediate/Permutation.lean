module

public import Ecma262.Runtime.EnumerationAudit.Immediate.Ordinary

@[expose] public section

namespace Ecma262.Runtime.Enumeration.Immediate

/-- The work list may be permuted and the delivered history may omit a
prefix from before a mode switch. The visited and ready lists are exact. -/
structure Equivalent (a b : Frontier) : Prop where
  current : a.current = b.current
  seen : a.visited = b.visited
  ready : a.ready = b.ready
  pending : match a.unprocessed, b.unprocessed with
    | none, none => True
    | some xs, some ys => xs.Perm ys
    | _, _ => False

variable {a b a' : Frontier} {s : ForInIterator} {δ : Dispatch} {h final : Heap}

theorem Equivalent.refl (a : Frontier) : Equivalent a a := by
  refine ⟨rfl,rfl,rfl,?_⟩
  cases a.unprocessed <;> simp

theorem Tracks.equivalent (fit : Tracks b s) : Equivalent (resumeFrontier s) b := by
  have info := switch_preserves s fit.unbuffered
  refine ⟨info.1.trans fit.current.symm,by simp [resumeFrontier,fit.unbuffered,fit.seen],
    info.2.2.2.trans fit.ready.symm,?_⟩
  rw [info.2.1]
  cases level : s.objectVisited
  · rw [(fit.fresh level).1]; trivial
  · obtain ⟨_,waiting,perm⟩ := fit.old level
    rw [waiting]; exact perm

theorem Equivalent.unscheduled (eq : Equivalent a b) (fresh : a.unprocessed = none) :
    b.unprocessed = none := by
  have same := eq.pending
  rw [fresh] at same
  cases current : b.unprocessed
  · rfl
  · rw [current] at same; contradiction

theorem Equivalent.waiting (eq : Equivalent a b) (pending : a.unprocessed = some names) :
    ∃ keys, b.unprocessed = some keys ∧ names.Perm keys := by
  have same := eq.pending
  rw [pending] at same
  cases current : b.unprocessed <;> rw [current] at same
  · contradiction
  · exact ⟨_,rfl,same⟩

theorem Equivalent.finished (eq : Equivalent a b) (empty : a.unprocessed = some []) :
    b.unprocessed = some [] := by
  obtain ⟨_,keys,perm⟩ := eq.waiting empty
  exact keys.trans (congrArg some perm.symm.eq_nil)

theorem Equivalent.remove (eq : Equivalent a b)
    (pending : a.unprocessed = some (left ++ name :: right)) :
    ∃ u v, b.unprocessed = some (u ++ name :: v) ∧ (left ++ right).Perm (u ++ v) := by
  obtain ⟨keys,waiting,perm⟩ := eq.waiting pending
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mp (show name ∈ left ++ name :: right by simp))
  exact ⟨u,v,waiting,(List.perm_middle.symm.trans (perm.trans List.perm_middle)).cons_inv⟩

theorem Equivalent.process (eq : Equivalent a b) (step : Process δ h a final a') :
    ∃ b', Process δ h b final b' ∧ Equivalent a' b' := by
  cases step with
  | ownKeys here first get =>
    refine ⟨_,.ownKeys (eq.current.symm.trans here) (eq.unscheduled first) get,
      eq.current,eq.seen,eq.ready,?_⟩
    exact List.Perm.refl _
  | refresh here pending get unique fresh =>
    obtain ⟨_,keys,perm⟩ := eq.waiting pending
    refine ⟨_,.refresh (eq.current.symm.trans here) keys get unique ?_,
      eq.current,eq.seen,eq.ready,perm.append_right _⟩
    intro key mem
    obtain ⟨found,new,notSeen⟩ := fresh key mem
    exact ⟨found,fun old => new (perm.mem_iff.mpr old),by rwa [← eq.seen]⟩
  | shadowed pending old =>
    obtain ⟨_,_,keys,perm⟩ := eq.remove pending
    exact ⟨_,.shadowed keys (by rwa [← eq.seen]),eq.current,eq.seen,eq.ready,perm⟩
  | @descriptor obj left name right _ _ p _ here pending fresh get =>
    obtain ⟨_,_,keys,perm⟩ := eq.remove pending
    refine ⟨_,.descriptor (eq.current.symm.trans here) keys (by rwa [← eq.seen]) get,?_⟩
    cases p with
    | none => exact ⟨eq.current,eq.seen,eq.ready,perm⟩
    | some d =>
      exact ⟨eq.current,congrArg (name :: ·) eq.seen,
        by simp only [Frontier.process,eq.ready],perm⟩
  | parent here empty get =>
    exact ⟨_,.parent (eq.current.symm.trans here) (eq.finished empty) get,rfl,eq.seen,eq.ready,True.intro⟩

theorem Equivalent.answer (eq : Equivalent a b) (step : Answer δ h a final a' result) :
    ∃ b', Answer δ h b final b' result ∧ Equivalent a' b' := by
  induction step generalizing b with
  | more first _ ih =>
    obtain ⟨_,move,equiv⟩ := eq.process first
    obtain ⟨_,later,equiv'⟩ := ih equiv
    exact ⟨_,.more move later,equiv'⟩
  | emit ready =>
    exact ⟨_,.emit (eq.ready.symm.trans ready),eq.current,eq.seen,rfl,eq.pending⟩
  | done atEnd empty ready =>
    exact ⟨_,.done (eq.current.symm.trans atEnd) (eq.unscheduled empty)
      (eq.ready.symm.trans ready),eq⟩

theorem Equivalent.interrupted (eq : Equivalent a b) (fail : Interrupted δ h a final err) :
    Interrupted δ h b final err := by
  induction fail generalizing b with
  | more step _ ih =>
    obtain ⟨_,move,equiv⟩ := eq.process step
    exact .more move (ih equiv)
  | failed failure =>
    apply Interrupted.failed
    cases failure with
    | keys here bad => exact .keys (eq.current.symm.trans here) bad
    | descriptor here pending fresh bad =>
      obtain ⟨_,_,keys,_⟩ := eq.remove pending
      exact .descriptor (eq.current.symm.trans here) keys (by rwa [← eq.seen]) bad
    | parent here empty bad => exact .parent (eq.current.symm.trans here) (eq.finished empty) bad

end Ecma262.Runtime.Enumeration.Immediate
