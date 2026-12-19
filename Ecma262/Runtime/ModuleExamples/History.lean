module

public import Ecma262.Runtime.ModuleExamples.Tables

@[expose] public section

namespace Ecma262.Runtime.ModuleExamples

open Runner

/-- Jobs resuming an await may leave all displayed fields unchanged.
Only suppress *consecutive* equal observations. Every job still has
its own RunPromiseJob derivation in the history. -/
def observe (current : Snapshot) (later : List Snapshot) : List Snapshot :=
  if later.head? = some current then later else current :: later

inductive History (δ : Dispatch) (r : Realm) (p : ObjectId) (n : Nat) :
    Heap → List Snapshot → Heap → Prop where
  | done (idle : h.contexts = []) (emptyQueue : h.promiseJobs = [])
      (read : snapshot h n p = some x) : History δ r p n h [x] h
  | next (read : snapshot h n p = some x)
      (step : RunPromiseJob δ (fun _ => r) r h job mid)
      (tail : History δ r p n mid states last) :
      History δ r p n h (observe x states) last

theorem History.drained {δ r p n h states last} (steps : History δ r p n h states last) :
    ∃ jobs, Drained δ (fun _ => r) r h jobs last := by
  induction steps with
  | done idle emptyQueue _ => exact ⟨[],.done idle emptyQueue⟩
  | next _ step _ ih =>
    obtain ⟨jobs,rest⟩ := ih
    exact ⟨_::jobs,.next step rest⟩

theorem History.first {δ r p n h states last} (steps : History δ r p n h states last) :
    snapshot h n p = states.head? := by
  cases steps with
  | done _ _ read => exact read
  | next read _ _ =>
    rw [read,observe]
    split
    · exact Eq.symm (by assumption)
    · rfl

theorem History.nonempty {δ r p n h states last} (steps : History δ r p n h states last) :
    states ≠ [] := by
  cases steps with
  | done => simp
  | next =>
    rw [observe]
    split
    · intro eq
      subst_vars
      contradiction
    · simp

theorem History.last {δ r p n h states last} (steps : History δ r p n h states last) :
    snapshot last n p = states.getLast? := by
  induction steps with
  | done _ _ read => exact read
  | @next _ _ _ _ states _ _ _ tail ih =>
    have := tail.nonempty
    rw [ih,observe]
    split
    · rfl
    · cases states with
      | nil => contradiction
      | cons => simp

structure Record (δ : Dispatch) (r : Realm) (p : ObjectId) (n : Nat) (h : Heap) where
  last : Heap
  states : List Snapshot
  supply : Supply
  proof : History δ r p n h states last

/-- Trust neither a job count nor an expected snapshot to decide when to
stop. Exhaustion of either search limit leaves the graph unverified. -/
def runJobs (δ : Dispatch) (frames : Frames δ) (r : Realm) (p : ObjectId) (n fuel : Nat) :
    Nat → Supply → (h : Heap) → Except String (Record δ r p n h)
  | count,s,h =>
    match read : snapshot h n p with
    | none => .error "missing module or top-level capability"
    | some x =>
      match idle : h.contexts with
      | _::_ => .error "unexpected active execution context"
      | [] =>
        match oldest : h.promiseJobs with
        | [] => .ok ⟨h,[x],s,.done idle oldest read⟩
        | job::rest =>
          match count with
          | 0 => .error "job search exhausted"
          | count+1 => do
            let ctx := jobContext (fun _ => r) r job
            let ⟨mid,out,ns,proof⟩ ← evaluateWith δ frames fuel s
              {h with contexts := [ctx],promiseJobs := rest} (runPromiseJob ctx.realm job.job)
            match out,proof with
            | .error _,_ => throw "Promise job completed abruptly"
            | .ok _,success =>
              let tail ← runJobs δ frames r p n fuel count ns {mid with contexts := []}
              return ⟨tail.last,observe x tail.states,tail.supply,
                .next read (.run idle oldest (prepared (fun _ => r) r job) success) tail.proof⟩

end Ecma262.Runtime.ModuleExamples
