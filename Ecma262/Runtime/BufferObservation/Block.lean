module

public import Ecma262.Runtime.MemoryStability.Records
public import Ecma262.Runtime.BufferGrowth
public import Ecma262.Runtime.Sharing.Construction

@[expose] public section

namespace Ecma262.Runtime.BufferObservation
open Memory Sharing
open Sharing.Grow (Request)
open Buffer (endian unpack)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

/-- Both the multi-task sharing semantics and completed agent runs have
full logs with host events, operational logs and growth-call records. -/
structure Ledger where
  log : Nat → List MemoryEntry
  localLog : Nat → List MemoryEntry
  recorded : Nat → Bool → GrowthCall → Prop

def sessions (ps : Participants) : Ledger :=
  ⟨Sharing.logs ps, Sharing.localLog ps,fun a little call =>
    ∃ p, ps a = some p ∧ call ∈ p.finish.growthCalls ∧
      p.dispatch.host.agent.littleEndian = little⟩

def programs (runs : Nat → Option AgentRun) (log : Nat → List MemoryEntry) : Ledger :=
  ⟨log, logsOf runs,fun a little call => ∃ r, runs a = some r ∧
    call ∈ r.finish.growthCalls ∧ r.dispatch.host.agent.littleEndian = little⟩

structure Consistent {E : Type} (x : Execution E) (ps : Ledger) : Prop where
  memory : x.Valid
  occurrence : ∀ a i m, (ps.localLog a)[i]? = some m →
    ∃ e, x.agent e = a ∧ Growth.position x ps.log e = i ∧ m.matchesEvent x e
  growth : ∃ mo, x.memoryOrder mo ∧ ∀ a little call, ps.recorded a little call →
    Growth.Observed x ps.log mo a little call

variable {E : Type} {x : Execution E} {ps : Ledger} {mo : Rel E}
  {a u w v y first : E} {little : Bool} {i n m cap k : Nat}


def Read (x : Execution E) (i : Nat) (a : E) : Prop :=
  (x.event a).reads ∧ (x.event a).sc ∧ (x.event a).region = some ⟨i,0,8⟩

def Store (x : Execution E) (i : Nat) (w : E) : Prop :=
  (x.event w).writes ∧ (x.event w).sc ∧ (x.event w).region = some ⟨i,0,8⟩

def written (x : Execution E) (little : Bool) (w : E) :=
  unpack (endian little (x.produced w))

def observed (x : Execution E) (little : Bool) (a : E) :=
  unpack (endian little (x.chosen a))

/-- A handled update has a growth-call record and a matching event.
The record supplies the global order condition via Sharing.Valid or CompletedRuns. -/
def Handled (x : Execution E) (ps : Ledger) (i cap : Nat) (little : Bool) (w : E) :=
  ∃ call, ps.recorded (x.agent w) little call ∧ call.block = i ∧
    call.update = some (Growth.position x ps.log w) ∧ call.requested ≤ cap ∧
    GrowthCall.installs i (encodeLength call.requested little) ⟨x.event w,x.chosen w⟩

/-- Successful CAS in the standard algorithm. The comparison value and
the replacement are byte-for-byte the recorded input and output. -/
def Exchange (x : Execution E) (i cap : Nat) (little : Bool) (w : E) :=
  ∃ old new, old < new ∧ new ≤ cap ∧ x.chosen w = encodeLength old little ∧
    x.event w = .rmw ⟨i,0,8⟩ (encodeLength new little) (fun _ payload => payload)

def Full (x : Execution E) (ps : Ledger) (i cap : Nat) (little : Bool) (first w : E) :=
  w = first ∨ Exchange x i cap little w ∨ Handled x ps i cap little w

/-- The pinned reads-bytes-from condition (53103) tests membership
of an integer in a memory range (52886). Unlike equal memory ranges,
it does not test the identities of the two blocks. State this extra
source discipline explicitly. -/
def SameBlock (x : Execution E) (i : Nat) :=
  ∀ a, Read x i a → ∀ w ∈ x.sources a, ∀ r, (x.event w).region = some r → r.block = i

/-- A length block is dedicated to the allocator and the two forms of
growth. The installation happens before uses of the initialized buffer.
No condition on the relative order of the writes, or on the values seen
by the getters, is included here. -/
structure Block (x : Execution E) (ps : Ledger) (i cap : Nat) (little : Bool) where
  first : E
  initial : Nat
  fits : initial ≤ cap
  bounded : cap < 2^53
  installed : x.event first = .write ⟨i,0,8⟩ .sc true (encodeLength initial little)
  same : SameBlock x i
  published : ∀ a, Read x i a → x.hb first a
  dedicated : ∀ w r, (x.event w).writes → (x.event w).region = some r → r.block = i →
    ((x.event w).init ∧ r.size = 1) ∨ Full x ps i cap little first w

variable (B : Block x ps i cap little)

theorem Store.written_eq (wr : Store x i w) :
    Growth.written x i little w = some (written x little w) := by
  obtain ⟨write,sc,region⟩ := wr
  unfold Growth.written written Execution.produced
  cases ev : x.event w <;> rw [ev] at write sc region <;> try contradiction
  case write r order tear payload =>
    cases order <;> try contradiction
    cases region
    simp
  case rmw => cases region; simp

theorem encoded (safe : n < 2^53) :
    unpack (endian little (encodeLength n little)) = n :=
  Request.decode ⟨0,0,0,little⟩ (by omega)

theorem size (little : Bool) (n : Nat) : (encodeLength n little).length = 8 :=
  Request.size ⟨0,0,0,little⟩ n

theorem Block.first_store (B : Block x ps i cap little) :
    Store x i B.first := by
  simp only [Store,B.installed]
  exact ⟨trivial,trivial,rfl⟩

theorem Block.first_value (B : Block x ps i cap little) :
    written x little B.first = B.initial := by
  simp only [written,Execution.produced,B.installed]
  exact encoded (Nat.lt_of_le_of_lt B.fits B.bounded)

theorem Block.full (B : Block x ps i cap little) (wr : Store x i w) :
    Full x ps i cap little B.first w :=
  (B.dedicated _ _ wr.1 wr.2.2 rfl).resolve_left (fun bad => by cases bad.2)

theorem Block.bounds (B : Block x ps i cap little) (all : Full x ps i cap little B.first w) :
    Store x i w ∧ (x.produced w).length = 8 ∧ written x little w ≤ cap := by
  rcases all with rfl|⟨old,new,_,fits,_,eq⟩|⟨call,_,_,_,fits,install⟩
  · exact ⟨B.first_store,by rw [Execution.produced,B.installed]; exact size ..,
      by rw [B.first_value]; exact B.fits⟩
  · simp only [written,Execution.produced,Store,eq]
    exact ⟨⟨trivial,trivial,rfl⟩,size ..,by rw [encoded (Nat.lt_of_le_of_lt fits B.bounded)]; exact fits⟩
  · have good := encoded (little := little) (Nat.lt_of_le_of_lt fits B.bounded)
    rcases install with ⟨tear,ev⟩|⟨f,ev,answer⟩
    · change x.event w = _ at ev
      simp only [written,Execution.produced,Store,ev]
      exact ⟨⟨trivial,trivial,rfl⟩,size ..,good.symm ▸ fits⟩
    · change x.event w = _ at ev
      change f (x.chosen w) _ = _ at answer
      simp only [written,Execution.produced,Store,ev,answer]
      exact ⟨⟨trivial,trivial,rfl⟩,size ..,good.symm ▸ fits⟩

/-- Independent sufficient condition for the additional block discipline.
A foreign writer covering any of these integer indices is either
superseded by the installation or happens after the read. This can be
checked without seeing the chosen bytes or reads-bytes-from assignment. -/
theorem same_of_separated (valid : x.Valid) (installed : Store x i first)
    (published : ∀ a, Read x i a → x.hb first a)
    (separated : ∀ a, Read x i a → ∀ w r, (x.event w).writes →
      (x.event w).region = some r → r.block ≠ i → ∀ j, j < 8 → r.contains j →
        x.hb w first ∨ x.hb a w) :
    SameBlock x i := by
  intro a rd w mem s reg
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨len,_,source⟩ := valid.sourcesOk _ _ rd.1 rd.2.2
  obtain ⟨write,r,range,cov⟩ := source _ _ hit
  cases Option.some.inj (reg.symm.trans range)
  obtain ⟨no,clear⟩ := valid.coherence _ _ _ _ rd.1 rd.2.2 hit
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  rw [len] at bound
  rcases separated a rd w s write reg ne j bound (by simpa using cov) with prior|later
  · exact clear ⟨first,⟨i,0,8⟩,installed.1,installed.2.2,
      ⟨Nat.zero_le _,by simpa using bound⟩,prior,published a rd⟩
  · exact no later

end Ecma262.Runtime.BufferObservation
