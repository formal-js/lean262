module

public import Ecma262.Runtime.Sharing.Session

@[expose] public section

namespace Ecma262.Runtime.Sharing
open Memory

/-- A participating agent can run several tasks, receiving or sending
shared backing storage between tasks. Its ECMAScript object map remains
local even when another participant uses the same local address. -/
structure Participant where
  dispatch : Dispatch
  start : Heap
  finish : Heap
  marks : List Mark
  made : Nat → Prop
  empty : start.memoryEvents = []
  initialCalls : start.growthCalls = []
  run : Session dispatch start finish marks made

abbrev Participants := Nat → Option Participant

def marks (ps : Participants) (a : Nat) : List Mark :=
  match ps a with
  | some p => p.marks
  | none => []

def logs (ps : Participants) (a : Nat) := (marks ps a).map Mark.entry

def localLog (ps : Participants) (a : Nat) :=
  match ps a with
  | some p => p.finish.memoryEvents
  | none => []

def operational (entry : MemoryEntry) : Bool :=
  match entry.event with
  | .host => false
  | _ => true

theorem filter (ms : List Mark) (clean : ∀ m, Mark.operation m ∈ ms → m.event ≠ .host) :
    (ms.map Mark.entry).filter operational = ms.filterMap Mark.localEntry := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun m h => clean m (.tail _ h))
    rw [List.map_cons,List.filter_cons,List.filterMap_cons]
    cases x with
    | operation m =>
      have ok := clean m (.head _)
      have yes : operational m = true := by
        unfold operational
        cases eq : m.event <;> first | rfl | contradiction
      simp only [Mark.entry,yes,ite_true,tail,Mark.localEntry]
    | send | receive => exact tail

theorem project (ps : Participants) (a : Nat) :
    (logs ps a).filter operational = localLog ps a := by
  unfold logs marks localLog
  cases eq : ps a with
  | none => rfl
  | some p =>
    have h := p.run.projection
    rw [p.empty,List.nil_append] at h
    exact (filter _ p.run.clean).trans h.symm

variable {E : Type} {x : Execution E} {ps : Participants} {a i : Nat}

def At (x : Execution E) (ps : Participants) (e : E) (m : Mark) : Prop :=
  (marks ps (x.agent e))[x.index e]? = some m

/-- The full order supplied by the host may include other synchronizing
actions. Here sends and receives are explicitly recorded host events,
one allowed mechanism under the memory model. -/
structure Valid (x : Execution E) (ps : Participants) : Prop where
  emitted : Generated x (logs ps)
  memory : x.Valid
  host : x.hostSpecific
  owners : ∀ a p, ps a = some p → p.dispatch.host.agentSignifier = a
  uniqueCreator : ∀ a b p q i, ps a = some p → ps b = some q → p.made i → q.made i → a = b
  capacities : ∀ a b p q i n k, ps a = some p → ps b = some q →
    p.finish.sharedBlocks i = some n → q.finish.sharedBlocks i = some k → n = k
  bounds : ∀ e r, (x.event e).region = some r →
    ∃ p cap, ps (x.agent e) = some p ∧ p.finish.sharedBlocks r.block = some cap ∧
      r.start + r.size ≤ cap
  growth : ∃ mo, x.memoryOrder mo ∧ ∀ a p, ps a = some p →
    ∀ call ∈ p.finish.growthCalls,
      Growth.Observed x (logs ps) mo a p.dispatch.host.agent.littleEndian call
  delivery : ∀ recv msg, At x ps recv (.receive msg) →
    ∃ sent, At x ps sent (.send msg) ∧ x.hostSync sent recv

theorem participant {m : Mark} (got : (marks ps a)[i]? = some m) :
    ∃ p, ps a = some p ∧ m ∈ p.marks := by
  unfold marks at got
  cases eq : ps a with
  | none => simp [eq] at got
  | some p => exact ⟨p,rfl,List.mem_of_getElem? (by simpa [eq] using got)⟩

theorem at_event (v : Valid x ps) (got : At x ps e m) :
    m.entry.matchesEvent x e := by
  have found : (logs ps (x.agent e))[x.index e]? = some m.entry := by
    unfold At at got
    simp [logs,got]
  obtain ⟨z,a,i,ok⟩ := v.emitted.emitted _ _ _ found
  rw [x.unique _ _ a i] at ok
  exact ok

theorem position (got : At x ps e (.operation m)) :
    (localLog ps (x.agent e))[Growth.position x (logs ps) e]? = some m := by
  obtain ⟨p,_,mem⟩ := participant got
  have clean := p.run.clean m mem
  have yes : operational m = true := by
    unfold operational
    cases eq : m.event <;> first | rfl | contradiction
  have found : (logs ps (x.agent e))[x.index e]? = some m := by
    unfold At at got
    simp [logs,got,Mark.entry]
  rw [←project]
  change ((logs ps (x.agent e)).filter operational)[(((logs ps (x.agent e)).take
    (x.index e)).filter operational).length]? = _
  generalize logs ps (x.agent e) = xs at *
  generalize x.index e = n at *
  induction xs generalizing n with
  | nil => simp at found
  | cons y ys ih =>
    cases n with
    | zero =>
      cases found
      simp [yes]
    | succ n =>
      rw [List.take_succ_cons,List.filter_cons,List.filter_cons]
      split <;> exact ih n found

/-- Compare a sent reference with the receiver's actual registered blocks.
This includes the hidden byte-length block of a growable buffer. -/
theorem delivery (v : Valid x ps) (got : At x ps recv (.receive msg)) :
    ∃ sent a b, At x ps sent (.send msg) ∧ x.hostSync sent recv ∧
      x.event sent = .host ∧ x.event recv = .host ∧
      ps (x.agent sent) = some a ∧ ps (x.agent recv) = some b ∧
      msg.Holds a.finish ∧ msg.Holds b.finish := by
  obtain ⟨sent,give,sync⟩ := v.delivery _ _ got
  obtain ⟨a,ha,ma⟩ := participant give
  obtain ⟨b,hb,mb⟩ := participant got
  obtain ⟨left,right⟩ := v.host _ _ sync
  exact ⟨sent,a,b,give,sync,left,right,ha,hb,a.run.published ma,b.run.acquired mb⟩

theorem ordered {a b : E} (sync : x.hostSync sent recv) (first : x.agentOrder a sent)
    (last : x.agentOrder recv b) : x.hb a b :=
  .trans (.edge (.inl first)) (.trans (.edge (.inr (.inl (.inr (.inr sync))))) (.edge (.inl last)))

/-- No byte may come from a write superseded by an intervening write
ordered before the read via this delivery. The coverage condition is the
draft's exact byte-location test in CoherentReads. -/
theorem excludes_old {read : E} (v : Valid x ps) (sync : x.hostSync sent recv)
    (first : x.agentOrder newer sent) (last : x.agentOrder recv read)
    (reads : (x.event read).reads) (range : (x.event read).region = some r)
    (writes : (x.event newer).writes) (dest : (x.event newer).region = some s)
    (covers : s.contains (r.start + offset)) (before : x.hb older newer) :
    (x.sources read)[offset]? ≠ some older := by
  intro source
  exact (v.memory.coherence read r offset older reads range source).2
    ⟨newer,s,writes,dest,covers,before,ordered sync first last⟩

theorem bytes (v : Valid x ps) (got : At x ps e (.operation m))
    (reads : m.event.reads) (range : m.event.region = some r) :
    (localLog ps (x.agent e))[Growth.position x (logs ps) e]? = some m ∧
    x.Compose r.start (x.sources e) m.chosen := by
  obtain ⟨ev,ch⟩ := at_event v got
  change x.event e = m.event at ev
  obtain ⟨_,_,reg,comp⟩ := v.memory.chosenOk e (ev.symm ▸ reads)
  rw [ev,range] at reg
  cases reg
  exact ⟨position got,ch reads ▸ comp⟩

end Ecma262.Runtime.Sharing
