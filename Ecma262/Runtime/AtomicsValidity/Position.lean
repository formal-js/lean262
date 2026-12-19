module

public import Ecma262.Runtime.MemoryStability.Records
public import Ecma262.Runtime.History
public import Ecma262.Runtime.AtomicsAudit.Memory

@[expose] public section

namespace Ecma262.Runtime.AtomicsValidity
open Memory MemoryStability AtomicsAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {E : Type} {x : Execution E} {e f : E} {wit : ExecutionWitness x}
  {platform : Platform} {runs : Nat → Option AgentRun} {δ : Dispatch}
  {joint : CompletedRuns wit platform runs} {h final : Heap} {i j a : Nat}
  {m l : MemoryEntry}

/-- An operational cut. There is no hypothesis here about the candidate
execution's events, sources, choices or order. In particular the host may
insert its own events anywhere among the agent's operational events. -/
def Cut (runs : Nat → Option AgentRun) (δ : Dispatch) (h : Heap) :=
  ∃ run, runs δ.host.agentSignifier = some run ∧ run.dispatch = δ ∧
    h.memoryEvents <+: run.finish.memoryEvents

theorem Cut.before (cut : Cut runs δ final) {α} {p : Program α} {out : Outcome α}
    (step : Runs δ h p final out) : Cut runs δ h := by
  obtain ⟨run,live,d,pre⟩ := cut
  exact ⟨run,live,d,step.history.events.trans pre⟩

theorem Cut.same (cut : Cut runs δ final) (events : h.memoryEvents = final.memoryEvents) :
    Cut runs δ h := by
  obtain ⟨run,live,d,pre⟩ := cut
  exact ⟨run,live,d,events.symm ▸ pre⟩

theorem Cut.settings (cut : Cut runs δ h) (joint : CompletedRuns wit platform runs) :
    Platform.ofSettings δ.host.agent = platform := by
  obtain ⟨run,live,d,_⟩ := cut
  rw [← d]
  exact (joint.settings _ _ live).2.1

/-- Obtain the public call and cut from the actual run of an agent.
The preceding computation supplies the arguments and can allocate, run
other methods, or establish the installation. No trace equation is supplied
by the caller. Both surrounding programs may emit other events. -/
theorem public_window (joint : CompletedRuns wit platform runs)
    {r : Realm} {op : AtomicsAudit.Method} {run : AgentRun} (member : runs a = some run)
    (before : Program (List Value)) (after : Value → Program run.resultType)
    (body : run.program = before.bind fun args => (publicCall r op args).bind after)
    {out : run.resultType} (ok : run.result = .ok out) :
    ∃ h args final v, Runs run.dispatch run.start before h (.ok args) ∧
      Runs run.dispatch h (publicCall r op args) final (.ok v) ∧
      Runs run.dispatch final (after v) run.finish (.ok out) ∧
      Cut runs run.dispatch final := by
  have go := run.evaluates
  rw [body,ok] at go
  obtain ⟨h,args,pre,tail⟩ := CollectionKeys.normal go
  obtain ⟨final,v,call,post⟩ := CollectionKeys.normal tail
  exact ⟨h,args,final,v,pre,call,post,run,by rw [(joint.settings _ _ member).1]; exact member,
    rfl,post.history.events⟩

/-- The event is unique by position, even if all of its fields and
chosen bytes are repeated. Positions count operational events only. -/
structure At (joint : CompletedRuns wit platform runs) (a i : Nat) (m : MemoryEntry) (e : E) :
    Prop where
  owner : x.agent e = a
  index : position joint e = i
  entry : m.matchesEvent x e
  kept : x.event e ≠ .host
  unique : ∀ f, x.agent f = a → x.event f ≠ .host → position joint f = i → f = e

theorem At.full_index (atEvent : At joint a i m e) : i ≤ x.index e := by
  rw [← atEvent.index]
  exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)

theorem At.ordered (left : At joint a i m e) (right : At joint a j l f) :
    (x.agentOrder e f ↔ i < j) ∧ (i < j → x.hb e f ∧ ∀ mo, x.memoryOrder mo → mo e f) := by
  have order := MemoryStability.order joint left.kept right.kept (left.owner.trans right.owner.symm)
  rw [left.index,right.index] at order
  refine ⟨order,fun lt => ?_⟩
  have hb : x.hb e f := .edge (.inl (order.mpr lt))
  exact ⟨hb,fun _ yes => yes.2.1 e f hb⟩

theorem Cut.event (cut : Cut runs δ final) (joint : CompletedRuns wit platform runs)
    (hit : final.memoryEvents[i]? = some m) :
    ∃ e, At joint δ.host.agentSignifier i m e := by
  obtain ⟨run,live,_,post,tail⟩ := cut
  have entry : (logsOf runs δ.host.agentSignifier)[i]? = some m := by
    unfold logsOf
    rw [live]
    change run.finish.memoryEvents[i]? = some m
    rw [← tail,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
    exact hit
  obtain ⟨e,agent,idx,ev,uniq⟩ := occurrence joint entry
  refine ⟨e,agent,idx,ev,?_,uniq⟩
  rw [← joint.operational] at entry
  have keep := List.getElem?_filter (List.getElem?_eq_some_iff.mp entry).choose entry
  intro bad
  rw [operationalEntry,←ev.1,bad] at keep
  contradiction

theorem Cut.last (cut : Cut runs δ final) (joint : CompletedRuns wit platform runs)
    (log : final.memoryEvents = h.memoryEvents ++ [m]) :
    ∃ e, At joint δ.host.agentSignifier h.memoryEvents.length m e := by
  apply cut.event joint
  rw [log,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

end Ecma262.Runtime.AtomicsValidity
