module

public import Ecma262.Runtime.ObjectGrouping.Session

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping.Entries
open ReferenceRecords
open ArgumentAudit (sync stepValue)
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r initial : Realm} {h final : Heap} {items value : Value}
    {target fn : ObjectId} {it : IteratorRecord}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The unconverted entry key, its associated value, and the actual
heap boundaries of one successful step. The final heap of one packet
is the initial heap of the next. -/
structure Packet where
  before : Heap
  fetched : Heap
  raw : Value
  value : Value
  afterCall : Heap

structure Processed (δ : Dispatch) (r : Realm) (it : IteratorRecord) (target fn : ObjectId)
    (p : Packet) : Prop where
  fetched : ∃ m item b o c,
    stepValue δ r it p.before m (.ok (some item)) ∧
    ArgumentAudit.expectObject item m b (.ok o) ∧
    method δ o (.get (key "0") (.object o)) b c (.ok p.raw) ∧
    method δ o (.get (key "1") (.object o)) c p.fetched (.ok p.value)
  called : ∃ answer, dispatchCall δ (.object fn) (.object target) [p.raw,p.value]
    p.fetched p.afterCall (.ok answer)

inductive History (δ : Dispatch) (r : Realm) (it : IteratorRecord) (target fn : ObjectId) :
    Heap → Heap → List Packet → Prop where
  | empty {h : Heap} : History δ r it target fn h h []
  | more (step : Processed δ r it target fn p)
      (tail : History δ r it target fn p.afterCall last ps) :
      History δ r it target fn p.before last (p::ps)

variable {δ : Dispatch} {v : Unit} {out : Outcome Unit}

private theorem extract
    (ran : Drain (turn δ r it target (.object fn)) h v final out) (ok : out = .ok ()) :
    ∃ last ps, History δ r it target fn h last ps ∧ stepValue δ r it last final (.ok none) := by
  induction ran with
  | done act => exact ⟨_,[],.empty,done_iff.mp act⟩
  | failed => contradiction
  | @advance _ start mid _ _ _ act _ ih =>
    obtain ⟨_,_,_,_,_,k,d,v,_,take,obj,getK,getV,call⟩ := next_iff.mp act
    obtain ⟨_,ps,t,stop⟩ := ih ok
    exact ⟨_,⟨start,d,k,v,mid⟩::ps,.more (p := ⟨start,d,k,v,mid⟩) ⟨⟨_,_,_,_,_,take,obj,getK,getV⟩,⟨_,call⟩⟩ t,stop⟩

theorem drain_ok :
    collect (turn δ r it target (.object fn)) () h final (.ok ()) ↔
    ∃ last ps, History δ r it target fn h last ps ∧ stepValue δ r it last final (.ok none) := by
  refine ⟨fun run => extract run rfl,?_⟩
  rintro ⟨last,ps,trace,stop⟩
  induction trace with
  | empty => exact .done (done_iff.mpr stop)
  | more step _ ih =>
    obtain ⟨_,_,_,_,_,take,obj,getK,getV⟩ := step.fetched
    obtain ⟨_,call⟩ := step.called
    exact .advance (next_iff.mpr ⟨_,_,_,_,_,_,_,_,_,take,obj,getK,getV,call⟩) (ih stop)

structure Session where
  target : ObjectId
  fn : ObjectId
  it : IteratorRecord
  begin : Heap
  last : Heap
  packets : List Packet

/-- No assumption of well-formedness, ownership, purity or privacy is
needed to recover the actual allocations, reads and calls. -/
structure Recorded (δ : Dispatch) (r : Realm) (items : Value) (h final : Heap) (s : Session) :
    Prop where
  ok : items.kind ≠ .undefined
  present : items.kind ≠ .null
  target : h.objects s.target = none
  fn : h.objects s.fn = none
  separate : s.fn ≠ s.target
  iterator : sync δ r items (start r h s.target s.fn) s.begin (.ok s.it)
  history : History δ r s.it s.target s.fn s.begin s.last s.packets
  stop : stepValue δ r s.it s.last final (.ok none)

theorem recorded :
    Runs dispatch h (fromEntries r items) final (.ok value) ↔
      ∃ s, Recorded dispatch r items h final s ∧ value = .object s.target := by
  constructor
  · intro run
    have checks : items.kind ≠ .undefined ∧ items.kind ≠ .null := by
      cases items <;> simp [Value.kind] <;> cases run
    obtain ⟨o,fn,free,room,diff,_,_,go⟩ := (started checks.1 checks.2).mp run
    obtain ⟨_,_,act,rfl,eq⟩ := followed_ok.mp go
    cases eq
    obtain ⟨_,_,iter,rest⟩ := followed_ok.mp act
    obtain ⟨_,_,trace,stop⟩ := drain_ok.mp rest
    exact ⟨⟨o,fn,_,_,_,_⟩,⟨checks.1,checks.2,free,room,diff,iter,trace,stop⟩,rfl⟩
  · rintro ⟨s,p,rfl⟩
    exact (started p.ok p.present).mpr ⟨s.target,s.fn,p.target,p.fn,p.separate,
      (other p.separate.symm).trans (Heap.get_set ..),adder ..,
      .inl ⟨_,(),.inl ⟨_,_,p.iterator,drain_ok.mpr ⟨_,_,p.history,p.stop⟩⟩,rfl,rfl⟩⟩

end Ecma262.Runtime.ObjectGrouping.Entries
