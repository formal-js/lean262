module

public import Ecma262.Memory.Agents
public import Ecma262.Memory.Composition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.MemoryStability
open Memory

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {E : Type} {x : Execution E} {e f w : E} {h : History x}
  {n k : Nat} {bs cs : Bytes} {wit : ExecutionWitness x} {platform : Platform}
  {runs : Nat → Option AgentRun} {r : Region}

/-- The single-agent slice of is-agent-order-before. -/
def slice (x : Execution E) (agent : Nat) (e f : E) :=
  x.agent e = agent ∧ x.agentOrder e f

/-- The program supplies the identification of the semantic read
across different executions. Event sets, schedules and the number of
other reads are allowed to differ. -/
abbrev ReadFamily := (E : Type) → Execution E → E → Prop

def possible (occurs : ReadFamily) (bs : Bytes) :=
  ∃ (E : Type) (x : Execution E) (e : E), occurs E x e ∧ Nonempty (ExecutionWitness x) ∧
    x.valueOfRead e bs

theorem possible_iff (occurs : ReadFamily) :
    (∃ value, possible occurs value) ↔
      ∃ (E : Type) (x : Execution E) (e : E), occurs E x e ∧ Nonempty (ExecutionWitness x) ∧
        (x.event e).reads := by
  constructor
  · rintro ⟨_,E,x,e,mem,w,reads,_⟩
    exact ⟨E,x,e,mem,w,reads⟩
  · rintro ⟨E,x,e,mem,⟨w⟩,reads⟩
    exact ⟨_,E,x,e,mem,⟨w⟩,w.valid.chosenOk e reads⟩

theorem retained (present : (h.atTime n).eventSet e) (later : n ≤ k) :
    (h.atTime k).eventSet e := by
  induction later with
  | refl => exact present
  | @step i _ ih =>
    generalize now : h.atTime (i+1) = c
    have step := h.step i
    rw [now] at step
    cases step with
    | idle => exact ih
    | emit ready => exact (CandidateExecution.append_events ready _).mpr (.inl ih)

/-- Once chosen, the bytes remain the only recorded value at every
later time and the only value justified by recursive composition.
The latter assertion is about a fixed execution, not all executions. -/
theorem stable (v : x.Valid) (choice : (h.atTime n).hasChoice e bs) (later : n ≤ k) :
    ((h.atTime k).hasChoice e cs ↔ cs = bs) ∧ (x.valueOfRead e cs ↔ cs = bs) := by
  obtain ⟨present,read,rfl⟩ := (h.choices n e bs).mp choice
  have actual := v.chosenOk e read
  exact ⟨by simp only [h.choices,retained present later,read,true_and],
    ⟨fun val => Execution.value_unique val actual,fun eq => eq.symm ▸ actual⟩⟩

/-- An occurrence's index in the concrete run, after deleting the host's
own entries. Synchronize and all shared-memory occurrences remain. -/
def position (joint : CompletedRuns wit platform runs) (e : E) : Nat :=
  (((joint.logs (x.agent e)).take (x.index e)).filter operationalEntry).length

private theorem project {ms : List MemoryEntry} {m : MemoryEntry}
    (hit : ms[n]? = some m) (keep : operationalEntry m = true) :
    (ms.filter operationalEntry)[((ms.take n).filter operationalEntry).length]? = some m := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  conv => lhs; arg 1; rw [← List.take_append_drop n ms,List.drop_eq_getElem_cons lt]
  rw [List.filter_append,List.filter_cons_of_pos keep,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

private theorem increasing {ms : List MemoryEntry} {m : MemoryEntry}
    (hit : ms[n]? = some m) (keep : operationalEntry m = true) (lt : n < k) :
    ((ms.take n).filter operationalEntry).length < ((ms.take k).filter operationalEntry).length := by
  rw [show k = n+1+(k-(n+1)) by omega,List.take_add,List.take_add_one,hit]
  simp [List.filter_append,keep]

private theorem retained_entry {m : MemoryEntry} (eq : x.event e = m.event)
    (kept : x.event e ≠ .host) : operationalEntry m = true := by
  unfold operationalEntry
  rw [← eq]
  cases ev : x.event e <;> first | rfl | exact False.elim (kept ev)

theorem operational (joint : CompletedRuns wit platform runs) (kept : x.event e ≠ .host) :
    ∃ run m, runs (x.agent e) = some run ∧ run.finish.memoryEvents[position joint e]? = some m ∧
      m.matchesEvent x e := by
  obtain ⟨m,hit,ev,value⟩ := joint.generated.covered e
  have entry := project hit (retained_entry ev kept)
  change ((joint.logs (x.agent e)).filter operationalEntry)[position joint e]? = some m at entry
  rw [joint.operational] at entry
  unfold logsOf at entry
  split at entry
  · simp at entry
  · exact ⟨_,_,by assumption,entry,ev,value⟩

private theorem before (joint : CompletedRuns wit platform runs) (kept : x.event e ≠ .host)
    (ordered : x.agentOrder e f) : position joint e < position joint f := by
  obtain ⟨_,hit,ev,_⟩ := joint.generated.covered e
  unfold position
  rw [← ordered.1]
  exact increasing hit (retained_entry ev kept) ordered.2

/-- The projection from a completed witness to the operational log
preserves and reflects order. In particular it cannot lose an SC event
or move it across either an SC or an unordered access. -/
theorem order (joint : CompletedRuns wit platform runs) (left : x.event e ≠ .host)
    (right : x.event f ≠ .host) (own : x.agent e = x.agent f) :
    x.agentOrder e f ↔ position joint e < position joint f := by
  refine ⟨before joint left,fun lt => ⟨own,?_⟩⟩
  rcases Nat.lt_trichotomy (x.index e) (x.index f) with lt'|eq|gt
  · exact lt'
  · cases x.unique _ _ own eq; exact False.elim (Nat.lt_irrefl _ lt)
  · exact False.elim (Nat.lt_asymm lt (before joint right ⟨own.symm,gt⟩))

private theorem lift_index {ms : List MemoryEntry} {m : MemoryEntry}
    (hit : (ms.filter operationalEntry)[n]? = some m) :
    ∃ i, ms[i]? = some m ∧ ((ms.take i).filter operationalEntry).length = n := by
  induction ms generalizing n with
  | nil => simp at hit
  | cons a tail ih =>
    cases keep : operationalEntry a with
    | false =>
      simp only [List.filter_cons,keep,Bool.false_eq_true,ite_false] at hit
      obtain ⟨i,p,q⟩ := ih hit
      exact ⟨i+1,p,by simp [keep,q]⟩
    | true =>
      rw [List.filter_cons_of_pos keep] at hit
      cases n with
      | zero => exact ⟨0,hit,rfl⟩
      | succ n =>
        obtain ⟨i,p,q⟩ := ih (n := n) hit
        exact ⟨i+1,p,by simp [keep,q]⟩

/-- Conversely every retained operational event, including repeated
identical records, occurs exactly once at its projected log index. -/
theorem occurrence (joint : CompletedRuns wit platform runs) {a : Nat} {m : MemoryEntry}
    (hit : (logsOf runs a)[n]? = some m) :
    ∃ e, x.agent e = a ∧ position joint e = n ∧ m.matchesEvent x e ∧
      ∀ f, x.agent f = a → x.event f ≠ .host → position joint f = n → f = e := by
  rw [← joint.operational] at hit
  obtain ⟨i,seen,idx⟩ := lift_index hit
  obtain ⟨e,own,whereIs,matchEntry⟩ := joint.generated.emitted _ _ _ seen
  have pos : position joint e = n := by unfold position; rw [own,whereIs,idx]
  have kept : x.event e ≠ .host := by
    have visible := List.getElem?_filter (List.getElem?_eq_some_iff.mp hit).choose hit
    intro host
    rw [operationalEntry,←matchEntry.1,host] at visible
    contradiction
  refine ⟨e,own,pos,matchEntry,?_⟩
  intro f atAgent emit same
  have eq := atAgent.trans own.symm
  rcases Nat.lt_trichotomy (x.index f) (x.index e) with lt|equal|gt
  · have bad := before joint emit ⟨eq,lt⟩
    omega
  · exact x.unique _ _ eq equal
  · have bad := before joint kept ⟨eq.symm,gt⟩
    omega

def payload (m : MemoryEntry) : Bytes :=
  match m.event with
  | .write _ _ _ bs => bs
  | .rmw _ bs op => op m.chosen bs
  | _ => []

theorem produced {m : MemoryEntry} (entry : m.matchesEvent x e) :
    x.produced e = payload m := by
  unfold Execution.produced payload
  rw [entry.1]
  cases eq : m.event <;> try rfl
  rw [entry.2 (by rw [eq]; trivial)]

/-- Each byte contributing to a recorded observation has a writer at
a particular agent and operational index. It is the corresponding byte
of the payload or of the complete RMW result produced by that run. -/
theorem source (joint : CompletedRuns wit platform runs)
    (choice : (wit.history.atTime n).hasChoice e bs)
    (range : (x.event e).region = some r) (j : Nat) (lt : j < r.size) :
    ∃ w s run m, (x.sources e)[j]? = some w ∧ runs (x.agent w) = some run ∧
      run.finish.memoryEvents[position joint w]? = some m ∧ m.event.writes ∧
      m.event.region = some s ∧ s.contains (r.start+j) ∧
      bs[j]? = (payload m)[r.start+j-s.start]? := by
  obtain ⟨_,read,rfl⟩ := (wit.history.choices n e bs).mp choice
  obtain ⟨length,_,src⟩ := wit.valid.sourcesOk e r read range
  have hit := List.getElem?_eq_getElem (l := x.sources e) (i := j) (by omega)
  obtain ⟨write,s,region,contains⟩ := src j _ hit
  obtain ⟨run,m,present,entry,same⟩ := operational joint (e := (x.sources e)[j]'(by omega))
    (by intro bad; rw [bad] at write; contradiction)
  refine ⟨_,s,run,m,hit,present,entry,same.1 ▸ write,same.1 ▸ region,contains,?_⟩
  rw [Execution.chosen_byte wit.valid.chosenOk read range hit,Execution.atAddress,region,
    produced same]

/-- If all writes covering some byte are erased, *no* valid witness
can retain that read, irrespective of the proposed source function. -/
theorem missing_writer (read : (x.event e).reads) (range : (x.event e).region = some r)
    (j : Nat) (lt : j < r.size)
    (missing : ∀ w s, (x.event w).writes → (x.event w).region = some s →
      ¬s.contains (r.start+j)) : ¬x.Valid := by
  intro v
  obtain ⟨len,_,src⟩ := v.sourcesOk e r read range
  obtain ⟨write,s,reg,inside⟩ :=
    src j _ (List.getElem?_eq_getElem (l := x.sources e) (i := j) (by omega))
  exact missing _ s write reg inside

end Ecma262.Runtime.MemoryStability
