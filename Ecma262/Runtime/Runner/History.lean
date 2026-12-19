module

public import Ecma262.Runtime.Runner.Modules
public import Ecma262.Runtime.Sharing.Frame

@[expose] public section

namespace Ecma262.Runtime.Runner
open Memory Sharing

variable {δ : Dispatch} {agent : Nat} {h mid final : Heap}

theorem Single.Verified.at_time (proof : Single.Verified agent h) (canBlock : Bool)
    (e : Fin h.memoryEvents.length) (k : Nat) (bytes : Bytes) :
    ((proof.witness canBlock).history.atTime k).hasChoice e bytes ↔
      e.val < k ∧ h.memoryEvents[e].event.reads ∧ bytes = h.memoryEvents[e].chosen := by
  rw [(proof.witness canBlock).history.choices]
  have own : ∀ e, (Single.execution agent h).agent e = agent := fun _ => rfl
  obtain ⟨es,shape,_,present⟩ := Sequential.record own k
  change (Sequential.snapshot (Single.execution agent h) agent k).eventSet e ∧ _ ↔ _
  simp only [CandidateExecution.eventSet,shape,List.mem_singleton,exists_eq_left,present]
  rfl

/-- An event already emitted in an earlier execution phase has the
same identity, address, value and source composition in the full log. -/
theorem Single.Verified.retained (proof : Single.Verified agent final)
    (prefixLog : Advances.Between h final) {m : MemoryEntry}
    (got : h.memoryEvents[i]? = some m) (read : m.event.reads) (canBlock : Bool) :
    ∃ e : Fin final.memoryEvents.length, e.val = i ∧
      (Single.execution agent final).event e = m.event ∧
      (Single.execution agent final).valueOfRead e m.chosen ∧
      ∀ k, ((proof.witness canBlock).history.atTime k).hasChoice e m.chosen ↔ i < k := by
  obtain ⟨suffix,eq,_⟩ := prefixLog.suffix
  have stay : final.memoryEvents[i]? = some m := by
    rw [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp got).choose,got]
  obtain ⟨lt,same⟩ := List.getElem?_eq_some_iff.mp stay
  let e : Fin final.memoryEvents.length := ⟨i,lt⟩
  have entry : final.memoryEvents[e] = m := same
  subst m
  exact ⟨e,rfl,rfl,proof.valid.chosenOk e read,fun k => by
    rw [proof.at_time]
    exact ⟨fun a => a.1,fun a => ⟨a,read,rfl⟩⟩⟩

theorem Waiters.Verified.at_time (proof : Waiters.Verified agent block h)
    (e : Fin h.memoryEvents.length) (k : Nat) (bytes : Bytes) :
    (proof.witness.history.atTime k).hasChoice e bytes ↔
      e.val < proof.timeline.pos k ∧ h.memoryEvents[e].event.reads ∧
        bytes = h.memoryEvents[e].chosen := by
  rw [proof.witness.history.choices]
  exact and_congr (proof.timeline.events (agent := agent) (fun _ => rfl) k e) Iff.rfl

/-- An event already emitted in an earlier execution phase has the
same identity, address, value and source composition in the full log. -/
theorem Waiters.Verified.retained (proof : Waiters.Verified agent block final)
    (prefixLog : Advances.Between h final) {m : MemoryEntry}
    (got : h.memoryEvents[i]? = some m) (read : m.event.reads) :
    ∃ e : Fin final.memoryEvents.length, e.val = i ∧
      (Waiters.execution agent final).event e = m.event ∧
      (Waiters.execution agent final).valueOfRead e m.chosen ∧
      ∀ k, (proof.witness.history.atTime k).hasChoice e m.chosen ↔ i < proof.timeline.pos k := by
  obtain ⟨suffix,eq,_⟩ := prefixLog.suffix
  have stay : final.memoryEvents[i]? = some m := by
    rw [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp got).choose,got]
  obtain ⟨lt,same⟩ := List.getElem?_eq_some_iff.mp stay
  let e : Fin final.memoryEvents.length := ⟨i,lt⟩
  have entry : final.memoryEvents[e] = m := same
  subst m
  exact ⟨e,rfl,rfl,proof.valid.chosenOk e read,fun k => by
    rw [proof.at_time]
    exact ⟨fun a => a.1,fun a => ⟨a,read,rfl⟩⟩⟩

theorem Drained.advances (drain : Drained δ owner r h queue final) :
    Advances.Between h final := by
  induction drain with
  | done => exact Advances.refl _ _
  | next step _ ih =>
    cases step with
    | run _ _ _ run => exact (Advances.runtime run).trans ih

/-- A prefix may end with queued work. Drained itself requires an empty
queue at its end, so use a separate relation for intermediate states. -/
inductive JobPrefix (δ : Dispatch) (owner : ScriptOrModule → Realm) (r : Realm) :
    Heap → List ScheduledPromiseJob → Heap → Prop
  | nil {h : Heap} : JobPrefix δ owner r h [] h
  | cons {h mid final : Heap} {j : ScheduledPromiseJob} {jobs : List ScheduledPromiseJob} (step : RunPromiseJob δ owner r h j mid)
      (tail : JobPrefix δ owner r mid jobs final) :
      JobPrefix δ owner r h (j :: jobs) final

theorem JobPrefix.advances (jobs : JobPrefix δ owner r h first mid) :
    Advances.Between h mid := by
  induction jobs with
  | nil => exact Advances.refl _ _
  | cons step _ ih =>
    cases step with
    | run _ _ _ run => exact (Advances.runtime run).trans ih

theorem Drained.boundary (drain : Drained δ owner r h (first ++ rest) final) :
    ∃ cut, JobPrefix δ owner r h first cut ∧ Drained δ owner r cut rest final := by
  induction first generalizing h with
  | nil => exact ⟨h,.nil,drain⟩
  | cons job jobs ih =>
    cases drain with
    | next step tail =>
      obtain ⟨cut,left,right⟩ := ih tail
      exact ⟨cut,.cons step left,right⟩

/-- A read from any point in a module job drain is still justified in
the complete memory execution after the namespace has been observed. -/
theorem Modules.retained {p : RealmLayout.Policies} {entry : JSString}
    {graph : List Modules.UnitSource} {inspect : ObjectId → Program α} {answer : α}
    (ok : normal (Modules.run p entry graph inspect parseBudget fuel jobLimit) = some answer) :
    let r := RealmLayout.realm p
    let host := Modules.host r graph
    let δ := Runner.dispatch r host
    ∃ m promise h queue last final, ∃ (proof : Waiters.Verified r.agentSignifier host.agentCanSuspend final),
      Runs δ empty (do initializeHostDefinedRealm r; Modules.launch r entry graph)
        h (.ok (m,promise)) ∧
      Drained δ (fun _ => r) r h queue last ∧
      Runs δ last (Modules.observe r m promise inspect) final (.ok answer) ∧
      ∀ left right, queue = left ++ right →
        ∃ cut, JobPrefix δ (fun _ => r) r h left cut ∧ Drained δ (fun _ => r) r cut right last ∧
          ∀ i ev, cut.memoryEvents[i]? = some ev → ev.event.reads →
            ∃ e : Fin final.memoryEvents.length, e.val = i ∧
              (Waiters.execution r.agentSignifier final).event e = ev.event ∧
              (Waiters.execution r.agentSignifier final).valueOfRead e ev.chosen ∧
              ∀ k, (proof.witness.history.atTime k).hasChoice e ev.chosen
                ↔ i < proof.timeline.pos k := by
  obtain ⟨_,trace,verified⟩ := normal_sound ok
  cases trace with
  | complete start jobs stop =>
    refine ⟨_,_,_,_,_,_,verified,start,jobs,stop,?_⟩
    intro left right eq
    rw [eq] at jobs
    obtain ⟨cut,before,after⟩ := jobs.boundary
    exact ⟨cut,before,after,fun _ _ got read =>
      verified.retained (after.advances.trans (Advances.runtime stop)) got read⟩

/-- Includes abrupt outcomes and any further JavaScript observation
performed before the result is displayed by the host. -/
theorem Single.source_certificate {p : Program α}
    (answer : Answer (fun h out => Runs δ empty p h out ∧ Verified δ.host.agentSignifier h)) :
    ∃ run : Runs δ empty p answer.heap answer.result,
      ∃ w : ExecutionWitness (Single.execution δ.host.agentSignifier answer.heap),
      Nonempty (CompletedRuns w (Platform.ofSettings δ.host.agent)
        (Single.runs (Single.pack run))) :=
  ⟨answer.proof.1,_,⟨answer.proof.2.completed answer.proof.1⟩⟩

/-- Includes abrupt outcomes and any further JavaScript observation
performed before the result is displayed by the host. -/
theorem Waiters.source_certificate {p : Program α}
    (answer : Answer (fun h out => Runs δ empty p h out ∧ Verified δ.host.agentSignifier δ.host.agentCanSuspend h)) :
    ∃ run : Runs δ empty p answer.heap answer.result,
      ∃ w : ExecutionWitness (Waiters.execution δ.host.agentSignifier answer.heap),
      Nonempty (CompletedRuns w (Platform.ofSettings δ.host.agent)
        (Single.runs (Single.pack run))) :=
  ⟨answer.proof.1,_,⟨answer.proof.2.completed answer.proof.1⟩⟩

end Ecma262.Runtime.Runner
