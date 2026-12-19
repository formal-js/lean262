module

public import Ecma262.Runtime.BufferObservation.Public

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

open BufferGrowth
variable {δ : Dispatch} {q : Request} {v : Value} {after : Heap}

theorem last_event (ok : Consistent x ps) {entry : MemoryEntry}
    (cut : z.memoryEvents <+: ps.localLog agent)
    (hit : z.memoryEvents.getLast? = some entry) :
    ∃ a, x.agent a = agent ∧ Growth.position x ps.log a + 1 = z.memoryEvents.length ∧
      entry.matchesEvent x a := by
  rw [List.getLast?_eq_getElem?] at hit
  obtain ⟨a,agent,idx,matched⟩ := occurrence ok cut hit
  have := (List.getElem?_eq_some_iff.mp hit).choose
  exact ⟨a,agent,by omega,matched⟩

/-- This is the direct shared-block store interpretation, not the
ill-typed literal call discussed by Sharing.Allocation.type_mismatch.
It identifies both the installed event and the live receiver. -/
theorem allocation (ok : Consistent x ps) {ctor : ObjectId}
    (run : Runs δ h (allocateSharedArrayBuffer r ctor n (some cap)) z (.ok o))
    (cut : z.memoryEvents <+: ps.localLog δ.host.agentSignifier) :
    n ≤ cap ∧ ∃ (msg : Payload) (i : Nat) (first : E), msg.capacity = cap ∧ msg.lengthBlock = some i ∧
      msg.Available z o ∧ x.agent first = δ.host.agentSignifier ∧
      Growth.position x ps.log first + 1 = z.memoryEvents.length ∧
      x.event first = .write ⟨i,0,8⟩ .sc true (encodeLength n δ.host.agent.littleEndian) := by
  obtain ⟨fits,msg,i,es,limit,ident,alive,eq⟩ := Allocation.allocated run
  have hit : z.memoryEvents.getLast? = some (Allocation.entry δ i n) := by
    rw [eq,List.getLast?_concat]
  obtain ⟨a,owner,pos,ev,_⟩ := last_event ok cut hit
  exact ⟨fits,msg,i,a,limit,ident,alive,owner,pos,ev⟩

/-- A successful grow either observed the requested length or
installed it. Only the unchanged case needs no write. -/
def Achieved (x : Execution E) (ps : Ledger) (i cap n : Nat) (little : Bool) (a : E) :=
  (Read x i a ∧ observed x little a = n) ∨
  (Store x i a ∧ written x little a = n ∧
    (Exchange x i cap little a ∨ Handled x ps i cap little a))

theorem retry_event (ok : Consistent x ps)
    (tail : retry δ q h z (.ok v)) (small : q.n < 2^53)
    (cut : z.memoryEvents <+: ps.localLog agent) :
    ∃ a, x.agent a = agent ∧ Growth.position x ps.log a + 1 = z.memoryEvents.length ∧
      Achieved x ps q.block q.cap q.n q.little a := by
  obtain ⟨_,first,reads,last,steps,finish⟩ := retry_ok.mp tail
  rcases finish with ⟨rfl,unchanged⟩|⟨rfl,lo,hi,_⟩
  · obtain ⟨prior,eq⟩ := List.getLast?_eq_some_iff.mp steps.endpoints.1
    subst last
    have hit : (DataBlocks.emit h (events q (first :: reads))).memoryEvents.getLast? =
        some (lengthRead q.block .sc (q.raw q.n)) := by
      rw [eq]
      simp only [DataBlocks.emit,events,List.map_append,List.map_cons,List.map_nil,
        ← List.append_assoc,List.getLast?_concat]
    obtain ⟨a,owner,pos,ev,ch⟩ := last_event ok cut hit
    have event : x.event a = .read ⟨q.block,0,8⟩ true true := ev
    have choice : x.chosen a = encodeLength q.n q.little := ch trivial
    refine ⟨a,owner,pos,.inl ⟨?_,?_⟩⟩
    · rw [Read,event]; exact ⟨trivial,trivial,rfl⟩
    · rw [observed,choice,encoded small]
  · have hit : (q.swap (DataBlocks.emit h (events q (first :: reads))) last).memoryEvents.getLast? =
        some ⟨.rmw q.region (q.raw q.n) (fun _ ys => ys),q.raw last⟩ :=
      List.getLast?_concat
    obtain ⟨a,owner,pos,ev,ch⟩ := last_event ok cut hit
    have event : x.event a = .rmw ⟨q.block,0,8⟩ (encodeLength q.n q.little)
        (fun _ ys => ys) := ev
    refine ⟨a,owner,pos,.inr ⟨?_,?_,.inl ⟨last,q.n,lo,hi,ch trivial,event⟩⟩⟩
    · rw [Store,event]; exact ⟨trivial,trivial,rfl⟩
    · simp only [written,Execution.produced,event,encoded small]

def Records (ps : Ledger) (δ : Dispatch) (z : Heap) :=
  ∀ call ∈ z.growthCalls, ps.recorded δ.host.agentSignifier δ.host.agent.littleEndian call

theorem handled_event (ok : Consistent x ps)
    (update : BufferGrowth.update δ.host.agent.littleEndian o n h after z)
    (small : n < 2^53) (cut : z.memoryEvents <+: ps.localLog δ.host.agentSignifier)
    (kept : Records ps δ z) :
    ∃ i cap a, Live o h i cap ∧ x.agent a = δ.host.agentSignifier ∧
      Growth.position x ps.log a < z.memoryEvents.length ∧
      Achieved x ps i cap n δ.host.agent.littleEndian a := by
  obtain ⟨block,j,m,⟨buf,c,slot,ident,bound,fits⟩,_,hit,install,rfl⟩ := update
  obtain ⟨a,owner,pos,ev,chosen⟩ := occurrence ok (h := after) cut hit
  have seen := kept ⟨block,n,h.memoryEvents.length,after.memoryEvents.length,some j⟩ (.head _)
  have found : Live o h block c := by
    obtain ⟨cell,atCell,value⟩ := Option.bind_eq_some_iff.mp slot
    exact ⟨_,_,8,atCell,value,bound,ident,Nat.le_refl _⟩
  have actual : GrowthCall.installs block (encodeLength n δ.host.agent.littleEndian)
      ⟨x.event a,x.chosen a⟩ := by
    rcases install with ⟨t,eq⟩|⟨f,eq,result⟩
    · exact .inl ⟨t,ev.trans eq⟩
    · refine .inr ⟨f,ev.trans eq,?_⟩
      rw [show (MemoryEntry.mk _ _).chosen = x.chosen a from rfl,chosen (by rw [eq]; trivial)]
      exact result
  refine ⟨block,c,a,found,owner,by rw [pos]; exact (List.getElem?_eq_some_iff.mp hit).choose,
    .inr ⟨?_,?_,.inr ⟨⟨block,n,h.memoryEvents.length,after.memoryEvents.length,some j⟩,
      by rw [owner]; exact seen,rfl,by rw [pos],fits,actual⟩⟩⟩
  · rcases actual with ⟨t,eq⟩|⟨f,eq,_⟩ <;>
      change x.event a = _ at eq <;> rw [Store,eq] <;> exact ⟨trivial,trivial,rfl⟩
  · rcases actual with ⟨t,eq⟩|⟨f,eq,result⟩
    · change x.event a = _ at eq
      simp only [written,Execution.produced,eq,encoded small]
    · change x.event a = _ at eq
      change f (x.chosen a) _ = _ at result
      simp only [written,Execution.produced,eq,result,encoded small]

/-- A subsequent read on the same range includes a successful
exchange or a host installation, or follows the unchanged read. -/
theorem Achieved.lower (seen : Achieved x ps i cap n little a)
    (B : Block x ps i cap little) (ok : Consistent x ps)
    (later : Read x i v') (before : x.hb a v') :
    n ≤ observed x little v' := by
  rcases seen with ⟨rd,eq⟩|⟨wr,eq,_⟩
  · rw [← eq]; exact B.monotone ok rd later before
  · obtain ⟨mo,order,inc⟩ := B.ordered ok
    obtain ⟨w,_,ww,bytes,_,_,_,latest⟩ := B.exact_read ok.memory later
    rw [← eq,observed,bytes]
    rcases latest mo order _ wr (order.2.1 _ _ before) with same|aw
    · rw [same]; exact Nat.le_refl _
    · exact inc _ _ wr ww aw

theorem live_agrees (avail : msg.Available h o) (block : msg.lengthBlock = some i)
    (live : Live o h k cap) : k = i ∧ cap = msg.capacity := by
  obtain ⟨_,cell,found,slot⟩ := avail
  obtain ⟨cell',b,sz,found',slot',limit,eq,_⟩ := live
  cases Option.some.inj (found.symm.trans found')
  cases Option.some.inj (slot.symm.trans slot')
  simp [Payload.slots,block] at limit eq
  exact ⟨eq.1.symm,limit.symm⟩

/-- This hypothesis only concerns the identity and capacity of the
receiver after conversion and a possible unhandled host action, not
observations of memory, event sources, or relative lengths. -/
def Stable (msg : Payload) (δ : Dispatch) (o : ObjectId) (n : Nat) (h : Heap) :=
  msg.Available h o ∧
    ∀ after, Runs δ h (δ.host.growBuffer o n) after (.ok false) → msg.Available after o

theorem choice_event (ok : Consistent x ps) (block : msg.lengthBlock = some i)
    (stable : Stable msg δ o n h) (small : n < 2^53)
    (step : BufferGrowth.choice δ o n h z (.ok v))
    (cut : z.memoryEvents <+: ps.localLog δ.host.agentSignifier)
    (kept : Records ps δ z) :
    ∃ a, x.agent a = δ.host.agentSignifier ∧ Growth.position x ps.log a < z.memoryEvents.length ∧
      Achieved x ps i msg.capacity n δ.host.agent.littleEndian a := by
  rcases (choice_ok.mp step).2 with ⟨after,_,handled⟩|⟨after,run,k,limit,live,tail⟩
  · obtain ⟨k,limit,a,live,owner,idx,consequence⟩ := handled_event ok handled small cut kept
    obtain ⟨rfl,rfl⟩ := live_agrees stable.1 block live
    exact ⟨a,owner,idx,consequence⟩
  · obtain ⟨rfl,rfl⟩ := live_agrees (stable.2 _ run) block live
    obtain ⟨a,owner,idx,consequence⟩ := retry_event ok tail small cut
    exact ⟨a,owner,by omega,consequence⟩

end Ecma262.Runtime.BufferObservation
