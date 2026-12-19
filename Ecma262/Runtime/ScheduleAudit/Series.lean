module

public import Ecma262.Runtime.ScheduleAudit.Plan

@[expose] public section

namespace Ecma262.Runtime.ScheduleAudit
open JobSchedule

/-- The four queues actually present on the heap. Generic jobs and
ordinary timeouts need no additional heap slot. -/
def Queues (h : Heap) (a : Agent) (q : List Job) : Prop :=
  h.promiseJobs = q.filterMap Job.promiseEntry ∧
  h.waitTimeouts = q.filterMap Job.timeoutEntry ∧
  h.cleanupJobs = q.filterMap Job.cleanupEntry ∧
  h.waiters.jobs a = q.filterMap Job.resolveEntry

def Admits (a : Agent) (p : Post) : Prop :=
  (Enqueue.mk a p.job).target = a ∧ (Enqueue.mk a p.job).admitted p.heap

/-- A certificate over finite lists and actual runtime runs. The head
job may enqueue any finite number of new occurrences, which are added
after all the previous pending occurrences. There is no clock, ticket
number, delivery order witness or unbounded trace in the input. -/
inductive Series (env : JobSchedule.Environment) (a : Agent) :
    Heap → List Job → Heap → List Row → Prop where
  | nil (empty : Queues h a []) : Series env a h [] h []
  | cons {h ready done next final : Heap} {j : Job} {q : List Job} {posts : List Post}
      (queues : Queues h a (j :: q)) (run : RunJobAt env a h j ready done next)
      (valid : ∀ p ∈ posts, Admits a p)
      (rest : Series env a next (q ++ posts.map Post.job) final rows) :
      Series env a h (j :: q) final (block h ready done j posts ++ rows)

variable {env : JobSchedule.Environment} {s : Plan} {a : Agent} {n : Nat} {activity : Nat → Prop}

def Proper (a : Agent) (row : Row) :=
  ∀ j, row.issued = some j → row.span = none ∧ Admits a ⟨row.heap,j⟩

theorem Series.proper (runs : Series env a h q final rows) :
    ∀ row ∈ rows, Proper a row := by
  induction runs with
  | nil => simp
  | @cons h ready done next final j q posts rows queues run valid rest ih =>
    intro row mem
    simp only [block,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at mem
    rcases mem with ((rfl|rfl|⟨p,mem,rfl⟩|rfl)|later)
    · intro _ eq; cases eq
    · intro _ eq; cases eq
    · intro _ eq; cases eq; exact ⟨rfl,valid p mem⟩
    · intro _ eq; cases eq
    · exact ih row later

namespace Plan

def Valid (s : Plan) (a : Agent) := ∀ row ∈ s.rows, Proper a row

theorem Valid.all (valid : s.Valid a) (n : Nat) : Proper a (s.atRow n) := by
  unfold atRow
  cases eq : s.rows[n]? with
  | none => intro _ impossible; cases impossible
  | some row => exact valid row (List.mem_of_getElem? eq)

theorem Valid.separated (valid : s.Valid a) : s.Separated := by
  intro n somePost
  cases eq : (s.atRow n).issued with
  | none => contradiction
  | some j => exact (valid.all n j eq).1

theorem Valid.issue (valid : s.Valid a) (issue : (s.trace a activity).issued n = some e) :
    e.issuer = a ∧ e.target = a ∧ e.admitted ((s.trace a activity).heap n e.issuer) := by
  obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp issue
  obtain ⟨_,owner,ok⟩ := valid.all n j found
  exact ⟨rfl,owner,by simpa only [trace,ite_true]⟩

def jobs (s : Plan) (a : Agent) (n : Nat) := (s.queue a n).map (·.2.job)

theorem Valid.pending (valid : s.Valid a) (activity : Nat → Prop) (n b : Nat) :
    (s.trace a activity).pending n b = if b = a then s.jobs a n else [] := by
  let t := s.trace a activity
  rw [project,jobs,← waiting_eq valid.separated a activity]
  have all : ∀ p ∈ waiting t n, p.2.target = a := by
    rintro ⟨i,e⟩ mem
    exact (valid.issue (waiting_iff.mp mem).2.1).2.1
  generalize waiting t n = ps at all ⊢
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have owner := all p (.head _)
    have tail := ih (fun x mem => all x (.tail _ mem))
    rw [List.filterMap_cons,owner,tail]
    by_cases eq : b = a
    · simp [eq]
    · simp [eq,Ne.symm eq]

theorem Valid.agree (valid : s.Valid a) (activity : Nat → Prop)
    (atBoundary : Queues (s.atRow n).heap a (s.jobs a n)) :
    (s.trace a activity).agrees n a := by
  unfold Trace.agrees
  rw [valid.pending]
  simpa only [trace,ite_true,Queues] using atBoundary

theorem Valid.other (valid : s.Valid a) (activity : Nat → Prop)
    (ne : b ≠ a) : (s.trace a activity).agrees n b := by
  unfold Trace.agrees
  rw [valid.pending,ite_eq_right ne]
  simp only [trace,ite_eq_right ne]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem here (rows : s.rows.drop n = r :: rest) : s.atRow n = r := by
  have h := congrArg (fun l => l[0]?) rows
  simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at h
  simp [atRow,h]

theorem advance (rows : s.rows.drop n = r :: rest) : s.rows.drop (n+1) = rest := by
  rw [← List.drop_drop,rows]
  rfl

theorem still (row : s.atRow n = r) (quiet : r.span = none) :
    (s.trace a activity).begins n = none := by
  simp [trace,row,quiet]
  split <;> rfl

theorem during {code : Bool} {posts : List Post}
    (rows : s.rows.drop n = posts.map (·.row code) ++ rest) :
    s.jobs a (n+posts.length) = s.jobs a n ++ posts.map Post.job ∧
    s.rows.drop (n+posts.length) = rest ∧
    ∀ i, n ≤ i → i < n+posts.length →
      (s.atRow i).span = none ∧ (s.atRow i).code = code := by
  induction posts generalizing n with
  | nil => simp at rows ⊢; exact ⟨rows,by intros; omega⟩
  | cons p posts ih =>
    rw [List.map_cons,List.cons_append] at rows
    have row := here rows
    have step : s.jobs a (n+1) = s.jobs a n ++ [p.job] := by
      simp [jobs,queue,row,Post.row]
    obtain ⟨eq,tail,inside⟩ := ih (advance rows)
    rw [List.length_cons,show n + (posts.length+1) = n+1+posts.length by omega,eq,step]
    refine ⟨by simp,tail,?_⟩
    intro i lo hi
    by_cases same : i = n
    · rw [same,row]; exact ⟨rfl,rfl⟩
    · exact inside i (by omega) hi

end Plan

end Ecma262.Runtime.ScheduleAudit
