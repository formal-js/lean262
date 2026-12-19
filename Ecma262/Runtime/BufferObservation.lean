module

public import Ecma262.Runtime.BufferObservation.After
public import Ecma262.Runtime.Runner.Certified

@[expose] public section

namespace Ecma262.Runtime.BufferObservation
open Memory Sharing
open Sharing.Grow (Request)
open Buffer (endian unpack)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {E : Type} {x : Execution E} {ps : Ledger} {mo : Rel E}
  {a u w v y first : E} {little : Bool} {i n m cap k : Nat}

open BufferAudit (Field)
open BufferConstructors (Record)
variable {r initial : Realm} {h h₁ h₂ z : Heap} {o o' : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {access : SharedAccess} {msg : Payload} {out out₁ out₂ : Outcome Value}
    {agent : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

variable {wit : ExecutionWitness x} {platform : Platform} {runs : Nat → Option AgentRun}
  {run : AgentRun} {participants : Participants} {p : Participant}

def pair (r : Realm) (o : ObjectId) : Program (Value × Value) := do
  let left ← Field.fetch r (.object o) (.bytes true)
  let right ← Field.fetch r (.object o) (.bytes true)
  return (left,right)

/-- In the observable outputs, both Numbers represent their integers
exactly, they lie in the initial-to-capacity interval, and comparing
the second to the first for strict decrease returns false. -/
def Results (initial cap : Nat) (values : Value × Value) :=
  ∃ n m : Nat, values = (.number (.ofInt n),.number (.ofInt m)) ∧
    initial ≤ n ∧ n ≤ m ∧ m ≤ cap ∧ Index.At (.ofInt n) n ∧ Index.At (.ofInt m) m ∧
    Number.lessThan (.ofInt m) (.ofInt n) = some false

theorem emitted (ins : Record r h true access) (es : List MemoryEntry) :
    Record r (DataBlocks.emit h es) true access := by
  have move {o k name n code} (m : BufferConstructors.Member r h o k name n code) :
      BufferConstructors.Member r (DataBlocks.emit h es) o k name n code := by
    obtain ⟨fn,label,desc,text,e⟩ := m
    exact ⟨fn,label,desc,text,⟨e.live⟩⟩
  exact ⟨⟨ins.constructor.live⟩,ins.global,ins.forward,ins.backward,ins.tag,ins.ordinary,
    move ins.species,fun impossible => by contradiction,fun row mem => move (ins.methods row mem)⟩

theorem pair_results (ok : Consistent x ps) (B : Block x ps i msg.capacity host.agent.littleEndian)
    (block : msg.lengthBlock = some i) (ins : Record r h true access) (alive : msg.Available h o)
    (go : Runs dispatch h (pair r o) z (.ok values))
    (cut : z.memoryEvents <+: ps.localLog host.agentSignifier) :
    Results B.initial msg.capacity values := by
  obtain ⟨mid,left,one,tail⟩ := CollectionKeys.normal go
  obtain ⟨after,right,two,done⟩ := CollectionKeys.normal tail
  cases done
  obtain ⟨bs,_,rfl,_⟩ := (Field.public_sample ins alive block).mp one
  have ins' : Record r (DataBlocks.emit h [lengthRead i .sc bs]) true access :=
    emitted ins _
  obtain ⟨a,b,s,t,_,lo,le,hi,cmp⟩ :=
    public_twice ok B block ins alive one (List.prefix_refl _) ins' alive two cut
  have bound := Nat.lt_of_le_of_lt hi B.bounded
  exact ⟨_,_,by rw [Except.ok.inj s.result,Except.ok.inj t.result],lo,le,hi,
    Index.at_ofInt _ (Nat.lt_of_le_of_lt le bound),Index.at_ofInt _ bound,cmp⟩

/-- The runner's proposal policy has this property independently
of the validity check. -/
theorem same_runner (agent i : Nat) (h : Heap) :
    SameBlock (Runner.Single.execution agent h) i := by
  intro a rd w mem r reg
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have found := Runner.Propose.source_at (log := h.memoryEvents) (e := a)
    (w := w) (i := j) (r := ⟨i,0,8⟩) rd.1 rd.2.2 hit
  obtain ⟨_,s,dest,same,_⟩ := found.2.2.2.1
  cases Option.some.inj (reg.symm.trans dest)
  exact same

theorem completed_prefix (joint : CompletedRuns wit platform runs)
    (member : runs agent = some run) (dispatchEq : run.dispatch = dispatch)
    {after : Program α} {result : Outcome α}
    (tail : Runs dispatch z after run.finish result) :
    z.memoryEvents <+: (programs runs joint.logs).localLog host.agentSignifier ∧
    Records (programs runs joint.logs) dispatch z := by
  have sign := (joint.settings _ _ member).1
  rw [dispatchEq] at sign
  constructor
  · change z.memoryEvents <+: logsOf runs (dispatch).host.agentSignifier
    rw [sign,logsOf,member]
    exact tail.history.events
  · intro call mem
    exact ⟨run,by rw [sign]; exact member,tail.history.calls.subset mem,
      by rw [dispatchEq]⟩

theorem session_calls {δ : Dispatch} {ms made} (tail : Session δ h z ms made) :
    h.growthCalls <:+ z.growthCalls := by
  induction tail with
  | start => exact List.suffix_refl _
  | run _ step _ ih => exact ih.trans step.history.calls
  | send _ _ ih | receive _ _ _ _ _ ih => exact ih

theorem session_prefix (valid : Sharing.Valid x participants)
    (member : participants agent = some p) (dispatchEq : p.dispatch = dispatch)
    {ms made} (tail : Session dispatch z p.finish ms made) :
    z.memoryEvents <+: (sessions participants).localLog host.agentSignifier ∧
    Records (sessions participants) dispatch z := by
  have sign := valid.owners _ _ member
  rw [dispatchEq] at sign
  constructor
  · change z.memoryEvents <+: Sharing.localLog participants (dispatch).host.agentSignifier
    rw [sign,Sharing.localLog,member]
    exact ⟨_,tail.projection.symm⟩
  · intro call mem
    exact ⟨p,by rw [sign]; exact member,(session_calls tail).subset mem,by rw [dispatchEq]⟩

/-- Use the agent's actual program, not an assumption that two
particular event records occur somewhere in its log. The surrounding
programs can themselves emit memory and synchronization events. -/
theorem completed (joint : CompletedRuns wit platform runs)
    (member : runs agent = some run) (dispatchEq : run.dispatch = dispatch)
    (before : Program ObjectId) (after : (Value × Value) → Program run.resultType)
    (program : run.program = before.bind fun obj => (pair r obj).bind after)
    {answer : run.resultType} (normal : run.result = .ok answer)
    (B : Block x (programs runs joint.logs) i msg.capacity host.agent.littleEndian)
    (block : msg.lengthBlock = some i)
    (ready : ∀ h o, Runs dispatch run.start before h (.ok o) →
      Record r h true access ∧ msg.Available h o) :
    ∃ h o z values, Runs dispatch run.start before h (.ok o) ∧
      Runs dispatch h (pair r o) z (.ok values) ∧ Results B.initial msg.capacity values ∧
      Runs dispatch z (after values) run.finish (.ok answer) := by
  have full := run.evaluates
  rw [dispatchEq,program,normal] at full
  obtain ⟨h,o,pre,tail⟩ := CollectionKeys.normal full
  obtain ⟨z,values,calls,post⟩ := CollectionKeys.normal tail
  obtain ⟨ins,alive⟩ := ready h o pre
  have cut := (completed_prefix joint member dispatchEq post).1
  exact ⟨h,o,z,values,pre,calls,pair_results (consistent_programs joint) B block ins alive
    calls cut,post⟩

theorem session (valid : Sharing.Valid x participants)
    (member : participants agent = some p) (dispatchEq : p.dispatch = dispatch)
    (B : Block x (sessions participants) i msg.capacity host.agent.littleEndian)
    (block : msg.lengthBlock = some i) (ins : Record r h true access) (alive : msg.Available h o)
    (go : Runs dispatch h (pair r o) z (.ok values))
    {ms made} (tail : Session dispatch z p.finish ms made) :
    Results B.initial msg.capacity values := by
  exact pair_results (consistent_sessions valid) B block ins alive go
    (session_prefix valid member dispatchEq tail).1

end Ecma262.Runtime.BufferObservation
