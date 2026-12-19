module

public import Ecma262.Runtime.JobSchedule

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ScheduleAudit
open JobSchedule

abbrev Ticket := Nat × Enqueue

/-- Keep occurrence identities even for two identical jobs posted from
the same script and agent. This uses only the public host observations. -/
def waiting (t : Trace) (n : Nat) : List Ticket :=
  (List.range n).filterMap fun i =>
    if t.launchedBefore n i then none else (t.issued i).map fun e => (i,e)

variable {t : Trace} {n i : Nat} {d : Delivery} {e : Enqueue}

theorem waiting_iff :
    (i,e) ∈ waiting t n ↔ i < n ∧ t.issued i = some e ∧ t.launchedBefore n i = false := by
  simp [waiting,List.mem_filterMap]
  grind

theorem launched :
    t.launchedBefore n i = true ↔ ∃ m d, m < n ∧ t.begins m = some d ∧ d.ticket = i := by
  simp [Trace.launchedBefore,List.any_eq_true,Option.any_eq_true]

theorem sorted (t : Trace) (n : Nat) :
    (waiting t n).Pairwise (fun x y => x.1 < y.1) := by
  apply List.pairwise_filterMap.mpr
  apply List.pairwise_lt_range.imp
  simp
  grind

theorem project (t : Trace) (n a : Nat) :
    t.pending n a = (waiting t n).filterMap fun p =>
      if p.2.target == a then some p.2.job else none := by
  rw [Trace.pending,waiting,List.filterMap_filterMap]
  congr 1
  funext i
  cases t.issued i <;> cases t.launchedBefore n i <;> simp

private theorem next (t : Trace) (n : Nat) :
    waiting t (n+1) =
      (waiting t n).filter (fun p => !(t.begins n).any (·.ticket == p.1)) ++
      (if t.launchedBefore (n+1) n then [] else ((t.issued n).map (n,·)).toList) := by
  rw [waiting,List.range_succ,List.filterMap_append,waiting,List.filter_filterMap]
  congr 1
  · congr 1
    funext i
    have h : t.launchedBefore (n+1) i =
        (t.launchedBefore n i || (t.begins n).any (·.ticket == i)) := by
      simp [Trace.launchedBefore,List.range_succ]
    rw [h]
    cases t.launchedBefore n i <;> cases t.issued i <;> simp [Option.filter]
    split <;> simp_all
  · simp only [List.filterMap_cons,List.filterMap_nil]
    cases t.launchedBefore (n+1) n <;> cases t.issued n <;> rfl

theorem idle (noLaunch : t.begins n = none) (noPost : t.issued n = none) :
    waiting t (n+1) = waiting t n := by
  simp [next,noLaunch,noPost]

theorem post (noLaunch : t.begins n = none) (issue : t.issued n = some e)
    (noEarly : ∀ m d, m < n → t.begins m = some d → d.ticket < m) :
    waiting t (n+1) = waiting t n ++ [(n,e)] := by
  have notStarted : t.launchedBefore (n+1) n = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨m,d,lt,starts,ticket⟩ := launched.mp h
    have : m ≠ n := fun eq => by cases eq; simp [noLaunch] at starts
    have := noEarly m d (by omega) starts
    omega
  simp [next,noLaunch,issue,notStarted]

theorem start (begins : t.begins n = some d) (noPost : t.issued n = none)
    (first : waiting t n = (d.ticket,e)::tail) : waiting t (n+1) = tail := by
  have order := sorted t n
  rw [first,List.pairwise_cons] at order
  simp only [next,begins,noPost,first]
  have step : tail.filter (fun p => !(d.ticket == p.1)) = tail := by
    apply List.filter_eq_self.mpr
    intro p mem
    simp [Nat.ne_of_lt (order.1 p mem)]
  simp [step]

/-- A locally verifiable discipline for a complete execution. Selecting
the oldest occurrence regardless of job kind is one permitted policy. -/
structure Discipline (env : JobSchedule.Environment) (t : Trace) : Prop where
  clock : ∀ n, AtMost (t.clock n) (t.clock (n+1))
  valid : ∀ i e, t.issued i = some e →
    env.localAgent e.issuer ∧ env.localAgent e.target ∧ e.admitted (t.heap i e.issuer)
  complete : ∀ i, ∃ n, i < n ∧ waiting t n = []
  delivery : ∀ n d, t.begins n = some d → ∃ e tail,
    waiting t n = (d.ticket,e) :: tail ∧ t.delivers env n d e ∧
    ∀ m, n < m → m < d.finish → t.begins m = none
  queues : ∀ n a, ¬t.inside n a → t.agrees n a

theorem Discipline.sound {env : JobSchedule.Environment} (ok : Discipline env t) : RunJobs env t := by
  have pending {n d} (begins : t.begins n = some d) :
      ∃ e, d.ticket < n ∧ t.issued d.ticket = some e ∧ t.launchedBefore n d.ticket = false := by
    obtain ⟨e,tail,head,_⟩ := ok.delivery n d begins
    exact ⟨e,waiting_iff.mp (head ▸ List.mem_cons_self : (d.ticket,e) ∈ waiting t n)⟩
  have once {n m d f} (one : t.begins n = some d) (two : t.begins m = some f)
      (same : d.ticket = f.ticket) : n ≤ m := by
    obtain ⟨_,_,_,clear⟩ := pending one
    exact Nat.le_of_not_lt fun lt => Bool.noConfusion
      (clear.symm.trans (launched.mpr ⟨m,f,lt,two,same.symm⟩))
  refine ⟨ok.clock,ok.valid,?_,fun _ _ _ _ one two eq =>
    Nat.le_antisymm (once one two eq) (once two one eq.symm),?_,?_,?_,ok.queues⟩
  · intro i e issued
    obtain ⟨n,lt,none⟩ := ok.complete i
    have ran : t.launchedBefore n i = true := by
      cases no : t.launchedBefore n i with
      | true => rfl
      | false =>
        have mem := waiting_iff.mpr ⟨lt,issued,no⟩
        simp [none] at mem
    obtain ⟨m,d,_,begin,ticket⟩ := launched.mp ran
    exact ⟨m,d,begin,ticket⟩
  · intro n d begin
    obtain ⟨e,tail,head,delivered,_⟩ := ok.delivery n d begin
    have mem : (d.ticket,e) ∈ waiting t n := by rw [head]; exact .head _
    exact ⟨e,(waiting_iff.mp mem).2.1,delivered⟩
  · intro n m d f e g one two _ before
    obtain ⟨_,_,_,_,clear⟩ := ok.delivery n d one.1
    apply Nat.le_of_not_lt; intro lt; have := (clear m before lt).symm.trans two.1; cases this
  · intro n m d f e g one two _ _ _ earlier
    obtain ⟨_,_,_,clear⟩ := pending one.1
    obtain ⟨p,tail,head,delivered,_⟩ := ok.delivery m f two.1
    apply Nat.lt_of_not_ge; intro late
    have notYet : t.launchedBefore m d.ticket = false := by
      apply Bool.eq_false_iff.mpr
      intro ran
      obtain ⟨i,b,lt,starts,ticket⟩ := launched.mp ran
      exact Bool.noConfusion (clear.symm.trans
        (launched.mpr ⟨i,b,by omega,starts,ticket⟩))
    have mem := waiting_iff.mpr ⟨Nat.lt_trans earlier delivered.1,one.2,notYet⟩
    have order := sorted t m
    rw [head,List.mem_cons] at mem
    rw [head,List.pairwise_cons] at order
    rcases mem with eq|rest
    · exact Nat.ne_of_lt earlier (congrArg Prod.fst eq)
    · exact Nat.lt_asymm earlier (order.1 _ rest)

end Ecma262.Runtime.ScheduleAudit
