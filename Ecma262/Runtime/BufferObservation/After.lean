module

public import Ecma262.Runtime.BufferObservation.Growth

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
open BufferPublic (Link publicCall)
open BigIntAudit.Width (index)
open WeakConstructors (enter)
variable {args : List Value} {res : Value} {fn : ObjectId}

theorem Records.before {δ : Dispatch} {p : Program α} {out : Outcome α}
    (kept : Records ps δ z) (run : Runs δ h p z out) : Records ps δ h :=
  fun call mem => kept call (run.history.calls.subset mem)

theorem public_grow (ok : Consistent x ps) (block : msg.lengthBlock = some i)
    (ins : Record r h true access)
    (link : Link r h true (lit "grow") 1 .grow fn)
    (stable : ∀ mid n,
      index dispatch r (argument args 0) (enter h r fn) mid (.ok n) →
      Stable msg dispatch o n mid)
    (grow : Runs dispatch h (publicCall r true (lit "grow") (.object o) args) h₁ (.ok res))
    (cut : h₁.memoryEvents <+: ps.localLog host.agentSignifier)
    (kept : Records ps dispatch h₁) :
    res = .undefined ∧ ∃ mid n a, index dispatch r (argument args 0) (enter h r fn) mid (.ok n) ∧
      n < 2^53 ∧ x.agent a = host.agentSignifier ∧ Growth.position x ps.log a < h₁.memoryEvents.length ∧
      Achieved x ps i msg.capacity n host.agent.littleEndian a := by
  obtain ⟨rfl,obj,mid,n,stop,found,converted,small,action,rfl⟩ :=
    (observed_ok ins link).mp grow
  have eq : obj = o := by
    simp only [BufferGrowth.check,Option.map_eq_some_iff] at found
    obtain ⟨_,_,eq⟩ := found
    split at eq
    · split at eq <;> cases eq; rfl
    · cases eq
  subst obj
  obtain ⟨a,owner,pos,seen⟩ := choice_event ok block (stable mid n converted) small action cut kept
  exact ⟨rfl,mid,n,a,converted,small,owner,pos,seen⟩

/-- A public grow, arbitrary intervening code and a later public
byteLength getter on a possibly different wrapper of the same storage.
The argument may execute arbitrary conversion code. The only slot
invariance needed here is the explicit Stable premise. -/
theorem public_after_grow (ok : Consistent x ps)
    (B : Block x ps i msg.capacity host.agent.littleEndian) (block : msg.lengthBlock = some i)
    (ins : Record r h true access) (link : Link r h true (lit "grow") 1 .grow fn)
    (stable : ∀ mid n,
      index dispatch r (argument args 0) (enter h r fn) mid (.ok n) →
      Stable msg dispatch o n mid)
    (grow : Runs dispatch h (publicCall r true (lit "grow") (.object o) args) h₁ (.ok res))
    {middle : Program α} {result : Outcome α}
    (more : Runs dispatch h₁ middle h₂ result)
    (ins' : Record r h₂ true access) (avail : msg.Available h₂ o')
    (get : Runs dispatch h₂ (Field.fetch r (.object o') (.bytes true)) z out)
    (cut : z.memoryEvents <+: ps.localLog host.agentSignifier)
    (kept : Records ps dispatch z) :
    res = .undefined ∧ ∃ (mid : Heap) (n m : Nat), index dispatch r (argument args 0) (enter h r fn) mid (.ok n) ∧
      out = .ok (.number (.ofInt m)) ∧ Index.At (.ofInt m) m ∧
      n ≤ m ∧ m ≤ msg.capacity ∧ Number.lessThan (.ofInt m) (.ofInt n) = some false := by
  obtain ⟨rfl,mid,n,a,convert,_,owner,pos,seen⟩ := public_grow ok block ins link stable grow
    (more.history.events.trans (get.history.events.trans cut)) ((kept.before get).before more)
  obtain ⟨_,b,s⟩ := public_event ok ins' avail block get cut
  have before : x.agentOrder a b := by
    apply ordered (ps := ps) (owner.trans s.owner.symm)
    rw [s.position]
    exact Nat.lt_of_lt_of_le pos more.history.events.length_le
  have low := seen.lower B ok s.read (.edge (.inl before))
  have high := (B.limits ok s.read).2
  have safe := Nat.lt_of_le_of_lt high B.bounded
  exact ⟨rfl,mid,n,_,convert,s.result,Index.at_ofInt _ safe,low,high,exact_order low safe⟩

end Ecma262.Runtime.BufferObservation
