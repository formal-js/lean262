module

public import Ecma262.Runtime.ScheduleAudit.Clock
public import Ecma262.Runtime.ScheduleAudit.Tickets

@[expose] public section

namespace Ecma262.Runtime.ScheduleAudit
open JobSchedule

/-- The heap at the actual instant of the enqueue, including its active
ScriptOrModule. A post is separate from a launch, even for a repeated job. -/
structure Post where
  heap : Heap
  job : Job

structure Row where
  heap : Heap
  issued : Option Job := none
  span : Option Nat := none
  code : Bool := false

def Post.row (p : Post) (code : Bool) : Row := ⟨p.heap,some p.job,none,code⟩

def eligible : Job → Bool
  | .promise p => p.realm.isSome
  | _ => true

def delivery (n ticket count : Nat) : Delivery :=
  ⟨ticket,n+1,n+2+count,n+2+count+1⟩

/-- One interval consists of the selection point, an invocation point,
each enqueue, and the return point. The following boundary is shared
with the next delivery (or starts the infinite idle suffix). -/
def block (h ready done : Heap) (job : Job) (posts : List Post) : List Row :=
  {heap := h,span := some posts.length} :: {heap := ready,code := eligible job} ::
    (posts.map (·.row (eligible job)) ++ [{heap := done}])

structure Plan where
  rows : List Row
  final : Heap

namespace Plan

def atRow (s : Plan) (n : Nat) : Row := s.rows[n]?.getD {heap := s.final}

/-- A finite list implementation of the ticket queue. Its agreement with
the trace definition will be proved below. -/
def queue (s : Plan) (a : Agent) : Nat → List Ticket
  | 0 => []
  | n+1 =>
    let q := s.queue a n
    let rest := if (s.atRow n).span.isSome then q.tail else q
    match (s.atRow n).issued with
    | none => rest
    | some j => rest ++ [(n,⟨a,j⟩)]

def blank : Heap := { objects := fun _ => none, envs := fun _ => none }

/-- The host supplies activity within invocation intervals. The
construction permits no positive language observation during a null-realm
job. The independent execution check uses withoutFunctionCode. -/
def trace (s : Plan) (a : Agent) (activity : Nat → Prop) : Trace where
  clock := clock
  heap n b := if b = a then (s.atRow n).heap else blank
  issued n := (s.atRow n).issued.map (Enqueue.mk a)
  begins n := match (s.queue a n).head? with
    | none => none
    | some first => (s.atRow n).span.map (delivery n first.1)
  evaluatingCode n b := b = a ∧ (s.atRow n).code = true ∧ activity n

variable {s : Plan} {a : Agent} {activity : Nat → Prop} {n : Nat}

theorem older (mem : x ∈ s.queue a n) : x.1 < n := by
  induction n with
  | zero => cases mem
  | succ n ih =>
    rw [queue] at mem
    dsimp only at mem
    split at mem
    · split at mem
      · exact Nat.lt_succ_of_lt (ih (List.mem_of_mem_tail mem))
      · exact Nat.lt_succ_of_lt (ih mem)
    · rw [List.mem_append] at mem
      rcases mem with mem|mem
      · split at mem
        · exact Nat.lt_succ_of_lt (ih (List.mem_of_mem_tail mem))
        · exact Nat.lt_succ_of_lt (ih mem)
      · obtain rfl := List.mem_singleton.mp mem
        exact Nat.lt_succ_self _

theorem earlier (begin : (s.trace a activity).begins n = some d) : d.ticket < n := by
  unfold trace at begin
  dsimp only at begin
  split at begin
  · cases begin
  · rename_i pair head
    obtain ⟨k,_,rfl⟩ := Option.map_eq_some_iff.mp begin
    exact older (List.mem_of_mem_head? head)

def Separated (s : Plan) := ∀ n, (s.atRow n).issued ≠ none → (s.atRow n).span = none

theorem waiting_eq (sep : s.Separated) (a : Agent) (activity : Nat → Prop) (n : Nat) :
    waiting (s.trace a activity) n = s.queue a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [queue]
    dsimp only
    cases issue : (s.atRow n).issued with
    | some j =>
      have no := sep n (by simp [issue])
      rw [post (e := ⟨a,j⟩) (by simp [trace,no]; split <;> rfl) (by simp [trace,issue])
        (fun _ _ _ begin => earlier begin),ih,no]
      rfl
    | none =>
      have nil : (s.trace a activity).issued n = none := by simp [trace,issue]
      cases len : (s.atRow n).span with
      | none =>
        rw [idle (by simp [trace,len]; split <;> rfl) nil,ih]
        rfl
      | some k =>
        cases q : s.queue a n with
        | nil =>
          rw [idle (by simp [trace,q]) nil,ih,q]
          rfl
        | cons x rest =>
          rw [start (d := delivery n x.1 k) (e := x.2) (tail := rest)
            (by simp [trace,len,q]) nil (by rw [ih,q]; rfl)]
          rfl

end Plan

end Ecma262.Runtime.ScheduleAudit
