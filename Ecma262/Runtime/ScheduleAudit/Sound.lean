module

public import Ecma262.Runtime.ScheduleAudit.Series

@[expose] public section

namespace Ecma262.Runtime.ScheduleAudit
open JobSchedule

structure From (env : JobSchedule.Environment) (a : Agent) (t : Trace) (n : Nat) : Prop where
  complete : ∀ i, ∃ k, i < k ∧ waiting t k = []
  delivery : ∀ i, n ≤ i → ∀ d, t.begins i = some d → ∃ e tail,
    waiting t i = (d.ticket,e) :: tail ∧ t.delivers env i d e ∧
    ∀ m, i < m → m < d.finish → t.begins m = none
  queues : ∀ i, n ≤ i → ¬t.inside i a → t.agrees i a

variable {env : JobSchedule.Environment} {s : Plan} {a : Agent} {n : Nat} {activity : Nat → Prop}

theorem Series.initial (runs : Series env a h q s.final rows)
    (loc : s.rows.drop n = rows) : (s.atRow n).heap = h := by
  cases runs with
  | nil =>
    have none := congrArg (fun l => l[0]?) loc
    simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_nil] at none
    simp [Plan.atRow,none]
  | cons =>
    rw [block,List.cons_append] at loc
    rw [Plan.here loc]

namespace Plan

theorem ended (valid : s.Valid a) (rows : s.rows.drop n = [])
    (queueEmpty : s.jobs a n = []) (quiet : Queues s.final a []) (activity : Nat → Prop) :
    From env a (s.trace a activity) n := by
  have empty : ∀ i, n ≤ i → s.atRow i = {heap := s.final} := by
    intro i le
    have len := congrArg List.length rows
    simp only [List.length_drop,List.length_nil] at len
    simp [atRow,List.getElem?_eq_none (show s.rows.length ≤ i by omega)]
  have eq : ∀ i, n ≤ i → s.queue a i = [] := by
    intro i le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction k with
    | zero => simpa [jobs] using queueEmpty
    | succ k ih => rw [Nat.add_succ,queue]; simp [empty _ (Nat.le_add_right _ _),ih]
  constructor
  · intro i
    exact ⟨i+n+1,by omega,by rw [waiting_eq valid.separated,eq _ (by omega)]⟩
  · intro i le d begins
    rw [still (empty _ le) rfl] at begins
    cases begins
  · intro i le _
    apply valid.agree
    rw [empty _ le,jobs,eq _ le]
    exact quiet

end Plan

set_option maxHeartbeats 1000000

theorem Series.sound (runs : Series env a h q final rows)
    (valid : s.Valid a) (activity : Nat → Prop)
    (atEnd : s.final = final) (loc : s.rows.drop n = rows) (queue : s.jobs a n = q) :
    From env a (s.trace a activity) n := by
  induction runs generalizing n with
  | nil quiet =>
    exact Plan.ended valid loc queue (atEnd ▸ quiet) activity
  | @cons rows h ready done next final j q posts queues run admitted rest ih =>
    let t := s.trace a activity
    let stop := n+2+posts.length
    rw [block,List.cons_append,List.cons_append,List.append_assoc] at loc
    have h0 := Plan.here loc
    have h1 := Plan.here (Plan.advance loc)
    have segment := Plan.advance (Plan.advance loc)
    obtain ⟨append,last,middle⟩ := Plan.during (a := a) segment
    rw [List.singleton_append] at last
    have ret := Plan.here last
    have more := Plan.advance last
    have after : (s.atRow (stop+1)).heap = next := by
      exact Series.initial (env := env) (a := a) (q := q ++ posts.map Post.job) (atEnd ▸ rest) more
    obtain ⟨⟨ticket,e⟩,tail,front,ej,others⟩ := List.map_eq_cons_iff.mp queue
    change e.job = j at ej
    have first : waiting t n = (ticket,e) :: tail :=
      (s.waiting_eq valid.separated a activity n).trans front
    obtain ⟨lt,post,_⟩ := waiting_iff.mp
      (show (ticket,e) ∈ waiting t n by rw [first]; exact .head _)
    obtain ⟨issuer,owner,ok⟩ := valid.issue post
    let d := delivery n ticket posts.length
    have start : t.started n d e := by
      refine ⟨?_,post⟩
      simp [t,Plan.trace,front,h0,d]
    have protectedInterval : ∀ i, n < i → i < stop+1 →
        t.begins i = none ∧ ((s.atRow i).code = true → eligible j = true) := by
      intro i lo hi
      by_cases before : i = n+1
      · subst i
        exact ⟨Plan.still h1 rfl,fun h => by rw [h1] at h; exact h⟩
      by_cases endPoint : i = stop
      · subst i
        exact ⟨Plan.still ret rfl,fun h => by rw [ret] at h; cases h⟩
      obtain ⟨span,code⟩ := middle i (by omega) (by omega)
      exact ⟨Plan.still rfl span,code.symm.trans⟩
    have delivered : t.delivers env n d e := by
      refine ⟨lt,by unfold d delivery; simp,show n+1 < stop by omega,
        Nat.lt_succ_self stop,?_,?_,?_⟩
      · intro delay timed
        exact delayed lt delay (ok.1 delay timed)
      · intro p job null i le hi code
        have allowed := (protectedInterval i le (Nat.lt_succ_of_lt hi)).2 code.2.1
        rw [← ej,job] at allowed
        simp [eligible,null] at allowed
      · rw [owner,ej]
        simp only [t,Plan.trace,ite_true,d,delivery,h0,h1,ret]
        rw [after]
        exact run
    have nextQueue : s.jobs a (stop+1) = q ++ posts.map Post.job := by
      have advance : s.jobs a (n+2) = q := by
        simp only [Plan.jobs,Plan.queue,h0,h1,front]
        exact others
      rw [advance] at append
      rw [Plan.jobs,Plan.queue]
      change (s.atRow stop) = _ at ret
      rw [ret]
      exact append
    have inductionStep := ih atEnd more nextQueue
    constructor
    · exact inductionStep.complete
    · intro i le f begins
      by_cases eq : i = n
      · subst i
        cases Option.some.inj (begins.symm.trans start.1)
        exact ⟨e,tail,first,delivered,fun m lo hi => (protectedInterval m lo hi).1⟩
      by_cases lt : i < stop+1
      · rw [(protectedInterval i (by omega) lt).1] at begins
        cases begins
      exact inductionStep.delivery i (by omega) f begins
    · intro i le outside
      by_cases eq : i = n
      · subst i
        apply valid.agree
        rw [h0,queue]
        exact queues
      by_cases lt : i < stop+1
      · exact False.elim (outside ⟨n,d,e,start,owner,by omega,lt⟩)
      exact inductionStep.queues i (by omega) outside

end Ecma262.Runtime.ScheduleAudit

namespace Ecma262.Runtime.ScheduleAudit
open JobSchedule

/-- Initial enqueue plus a serial execution. This is a computable host
observation, given the finite list of runtime boundary snapshots. -/
def arrange (first : Post) (rows : List Row) (final : Heap) : Plan :=
  ⟨first.row false :: rows,final⟩

theorem schedule {env : JobSchedule.Environment} {a : Agent} {first : Post}
    (agent : env.localAgent a) (quiet : Queues first.heap a []) (allowed : Admits a first)
    (runs : Series env a h [first.job] final rows) (activity : Nat → Prop) :
    RunJobs env ((arrange first rows final).trace a activity) := by
  let s := arrange first rows final
  let t := s.trace a activity
  have valid : s.Valid a := by
    intro row mem
    rcases List.mem_cons.mp mem with rfl|later
    · intro _ eq; cases eq; exact ⟨rfl,allowed⟩
    · exact runs.proper row later
  have ok : From env a t 1 := runs.sound valid activity rfl rfl rfl
  apply Discipline.sound
  refine ⟨monotone,?_,ok.complete,?_,?_⟩
  · intro i e post
    obtain ⟨eq,owner,checked⟩ := valid.issue post
    exact ⟨eq ▸ agent,owner ▸ agent,checked⟩
  · intro i d begins
    cases i with
    | zero => cases begins
    | succ i => exact ok.delivery _ (by omega) d begins
  · intro i b outside
    by_cases eq : b = a
    · subst b
      cases i with
      | zero => exact valid.agree activity quiet
      | succ i => exact ok.queues _ (by omega) outside
    · exact valid.other activity eq

end Ecma262.Runtime.ScheduleAudit
