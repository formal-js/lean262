module

public import Ecma262.Runtime.ScheduleAudit.Tickets
public import Ecma262.Runtime.WeakModel

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Jobs
open JobSchedule ScheduleAudit
set_option maxRecDepth 8192

variable {env : JobSchedule.Environment} {t : Trace} {e g : Enqueue}
  {i j n m : Nat} {d b : Delivery}

/-- Delivery identities matter. Two enqueue calls may carry identical
closures and realms, and each must still be delivered once. -/
theorem unique (s : RunJobs env t) (first : t.begins n = some d)
    (second : t.begins m = some b) (same : d.ticket = b.ticket) :
    n = m ∧ d = b := by
  obtain rfl := s.once _ _ _ _ first second same
  exact ⟨rfl,Option.some.inj (first.symm.trans second)⟩

theorem pending_iff (s : RunJobs env t) (begins : t.started n d e) :
    (d.ticket,e) ∈ waiting t m ↔ d.ticket < m ∧ m ≤ n := by
  rw [waiting_iff]
  constructor
  · rintro ⟨before,_,still⟩
    refine ⟨before,Nat.le_of_not_lt ?_⟩
    intro late
    have yes := launched.mpr (show ∃ k f, k < m ∧ t.begins k = some f ∧ f.ticket = d.ticket from
      ⟨n,d,late,begins.1,rfl⟩)
    rw [still] at yes
    contradiction
  · rintro ⟨before,early⟩
    refine ⟨before,begins.2,Bool.eq_false_iff.mpr ?_⟩
    intro yes
    obtain ⟨_,_,past,start,ticket⟩ := launched.mp yes
    exact Nat.not_lt_of_ge early ((unique s start begins.1 ticket).1 ▸ past)

theorem lifetime (s : RunJobs env t) (issue : t.issued i = some e) :
    ∃ n d, d.ticket = i ∧ t.started n d e ∧ t.delivers env n d e ∧
      (∀ m, (i,e) ∈ waiting t m ↔ i < m ∧ m ≤ n) ∧
      (∀ k b, t.begins k = some b → b.ticket = i → k = n ∧ b = d) ∧
      (t.heap n e.target).contexts = [] ∧ (t.heap d.finish e.target).contexts = [] := by
  obtain ⟨n,d,begins,rfl⟩ := s.future _ _ issue
  obtain ⟨_,found,exec⟩ := s.executes _ _ begins
  cases Option.some.inj (found.symm.trans issue)
  have run : RunJob env e.target (t.heap n e.target) e.job (t.heap d.finish e.target) :=
    ⟨_,_,exec.2.2.2.2.2.2⟩
  have start : t.started n d e := ⟨begins,issue⟩
  exact ⟨n,d,rfl,start,exec,fun _ => pending_iff s start,fun _ _ launch eq =>
    unique s launch begins eq,run.boundaries⟩

theorem promise_order (s : RunJobs env t) (one : t.started n d e) (two : t.started m b g)
    (same : e.target = g.target) (p : e.job.promiseEntry.isSome = true)
    (q : g.job.promiseEntry.isSome = true) :
    d.ticket < b.ticket ↔ d.finish ≤ m := by
  constructor
  · intro lt
    exact s.exclusive _ _ _ _ _ _ one two same (s.fifo _ _ _ _ _ _ one two same p q lt)
  · intro le
    obtain ⟨_,_,delivery⟩ := s.executes _ _ one.1
    have before : n < m := Nat.lt_of_lt_of_le
      (Nat.lt_trans delivery.2.1 (Nat.lt_trans delivery.2.2.1 delivery.2.2.2.1)) le
    rcases Nat.lt_trichotomy d.ticket b.ticket with lt|eq|gt
    · exact lt
    · exact False.elim ((Nat.ne_of_lt before) (unique s one.1 two.1 eq).1)
    · exact False.elim (Nat.lt_asymm before (s.fifo _ _ _ _ _ _ two one same.symm q p gt))

end Ecma262.Runtime.HostLayer.Jobs
