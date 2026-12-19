module

public import Ecma262.Runtime.BufferObservation.Track
public import Ecma262.Runtime.BufferAudit
public import Ecma262.IndexProof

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

/-- Identify the particular full-trace event of the public getter by
the number of preceding operational entries, including duplicate reads. -/
structure Sample (x : Execution E) (ps : Ledger) (agent i : Nat) (little : Bool)
    (h : Heap) (out : Outcome Value) (a : E) : Prop where
  owner : x.agent a = agent
  position : Growth.position x ps.log a = h.memoryEvents.length
  event : x.event a = .read ⟨i,0,8⟩ true true
  result : out = .ok (.number (.ofInt (observed x little a)))

theorem Sample.read (s : Sample x ps agent i little h out a) : Read x i a := by
  rw [Read,s.event]
  exact ⟨trivial,trivial,rfl⟩

theorem public_event (ok : Consistent x ps)
    (ins : Record r h true access) (alive : msg.Available h o) (block : msg.lengthBlock = some i)
    (go : Runs dispatch h (Field.fetch r (.object o) (.bytes true)) z out)
    (cut : z.memoryEvents <+: ps.localLog host.agentSignifier) :
    z.memoryEvents.length = h.memoryEvents.length + 1 ∧
    ∃ a, Sample x ps host.agentSignifier i host.agent.littleEndian h out a := by
  obtain ⟨bs,_,rfl,rfl⟩ := (Field.public_sample ins alive block).mp go
  have hit : (DataBlocks.emit h [lengthRead i .sc bs]).memoryEvents[h.memoryEvents.length]? =
      some (lengthRead i .sc bs) := by
    change (h.memoryEvents ++ [lengthRead i .sc bs])[_]? = _
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  obtain ⟨a,ha,idx,ev,chosen⟩ := occurrence ok cut hit
  refine ⟨by simp [DataBlocks.emit],a,ha,idx,ev,?_⟩
  have eq : x.chosen a = bs := chosen trivial
  rw [observed,eq]

/-- A source of the installed getter's actual result. The value is
exact as a finite nonnegative binary64 integer, including positive
zero, and the source is latest in every admissible memory order. -/
theorem Sample.source (s : Sample x ps agent i little h out a)
    (B : Block x ps i cap little) (ok : Consistent x ps) :
    ∃ w, Store x i w ∧ x.hb w a ∧ w ∈ x.sources a ∧ (∀ v ∈ x.sources a, v = w) ∧
      (∀ mo, x.memoryOrder mo → ∀ v, Store x i v → mo v a → v = w ∨ mo v w) ∧
      out = .ok (.number (.ofInt (written x little w))) ∧
      Index.At (.ofInt (written x little w)) (written x little w) ∧
      B.initial ≤ written x little w ∧ written x little w ≤ cap := by
  obtain ⟨w,mem,store,same,before,limit,all,latest⟩ := B.exact_read ok.memory s.read
  have eq : observed x little a = written x little w := by rw [observed,same,written]
  exact ⟨w,store,before,mem,all,latest,by rw [s.result,eq],
    Index.at_ofInt _ (Nat.lt_of_le_of_lt limit B.bounded),
    eq ▸ (B.limits ok s.read).1,limit⟩

theorem exact_order (le : n ≤ m) (bounded : m < 2^53) :
    Number.lessThan (.ofInt m) (.ofInt n) = some false := by
  obtain ⟨p,left,lp⟩ := Index.at_ofInt n (Nat.lt_of_le_of_lt le bounded)
  obtain ⟨q,right,rq⟩ := Index.at_ofInt m bounded
  rw [left,right,Number.lessThan,lp,rq]
  simp [Number.signed]
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr le) (Int.natCast_nonneg _)

theorem public_twice (ok : Consistent x ps)
    (B : Block x ps i msg.capacity host.agent.littleEndian)
    (block : msg.lengthBlock = some i)
    (ins : Record r h true access) (alive : msg.Available h o)
    (left : Runs dispatch h (Field.fetch r (.object o) (.bytes true)) h₁ out₁)
    (intervening : h₁.memoryEvents <+: h₂.memoryEvents)
    (ins' : Record r h₂ true access) (alive' : msg.Available h₂ o')
    (right : Runs dispatch h₂ (Field.fetch r (.object o') (.bytes true)) z out₂)
    (cut : z.memoryEvents <+: ps.localLog host.agentSignifier) :
    ∃ a b, Sample x ps host.agentSignifier i host.agent.littleEndian h out₁ a ∧
      Sample x ps host.agentSignifier i host.agent.littleEndian h₂ out₂ b ∧
      x.agentOrder a b ∧ B.initial ≤ observed x host.agent.littleEndian a ∧
      observed x host.agent.littleEndian a ≤ observed x host.agent.littleEndian b ∧
      observed x host.agent.littleEndian b ≤ msg.capacity ∧
      Number.lessThan (.ofInt (observed x host.agent.littleEndian b))
        (.ofInt (observed x host.agent.littleEndian a)) = some false := by
  obtain ⟨_,b,sb⟩ := public_event ok ins' alive' block right cut
  obtain ⟨len,a,sa⟩ := public_event ok ins alive block left
    (intervening.trans (right.history.events.trans cut))
  have before : x.agentOrder a b := by
    apply ordered (ps := ps) (sa.owner.trans sb.owner.symm)
    rw [sa.position,sb.position]
    have := intervening.length_le
    omega
  have le := B.monotone ok sa.read sb.read (.edge (.inl before))
  have bound := (B.limits ok sb.read).2
  exact ⟨a,b,sa,sb,before,(B.limits ok sa.read).1,le,bound,
    exact_order le (Nat.lt_of_le_of_lt bound B.bounded)⟩

end Ecma262.Runtime.BufferObservation
