module

public import Ecma262.Runtime.AtomicsAudit.Section
public import Ecma262.Runtime.ProxyAudit.Create
public import Ecma262.Runtime.AtomicModification.Events

@[expose] public section

namespace Ecma262.Runtime.AtomicsAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
open Memory.Waiters (Deadline)
open AtomicWait (Mode Destination)
open CollectionKeys (normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {fn err : ObjectId} {op : Method} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {v : Value} {k : Memory.Waiters.Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

open Memory Buffer
variable {o obj : ObjectId} {i block capacity : Nat} {t : Element} {x : Numeric}
  {dur : Option Nat} {e seen : Value} {dest : Destination} {due : Deadline}

theorem slots {buf : BufferSlots} :
    Runs δ h (bufferSlots o) final (.ok buf) ↔
      final = h ∧ ∃ c, h.objects o = some c ∧ c.buffer = some buf := by
  constructor
  · intro run
    obtain ⟨_,_,read,resolve⟩ := normal run
    obtain ⟨_,live,rfl,eq⟩ := EnvironmentRecords.issued read
    cases eq
    exact ⟨(needed resolve).1,_,live,(needed resolve).2⟩
  · rintro ⟨rfl,c,found,buf⟩
    refine .step (.read found) ?_
    simp only [Program.bind,buf]
    exact .step .resolve .done

theorem bytes {bs : Bytes} (nt : t.noTear true = true) :
    Runs δ h (getRawBytesFromSharedBlock (.shared block capacity) i t true .sc) final (.ok bs) ↔
    i + t.size ≤ capacity ∧ bs.length = t.size ∧
      final = DataBlocks.emit h [⟨.read ⟨block,i,t.size⟩ true true,bs⟩] := by
  change Runs _ _ (do
    DataBlocks.rangeTest (.shared block capacity) i t.size
    Program.issue (.recordRead ⟨block,i,t.size⟩ true (true && t.noTear true))) _ _ ↔ _
  rw [nt]
  by_cases fits : i + t.size ≤ capacity
  · rw [DataBlocks.in_range (b := .shared block capacity) fits]
    constructor
    · intro run
      obtain ⟨_,size,eq,obs⟩ := DataBlocks.evidence ((HostLayer.issue_iff
        (cmd := .recordRead ⟨block,i,t.size⟩ true true)).mp run)
      cases obs
      exact ⟨fits,size,eq⟩
    · rintro ⟨_,size,rfl⟩
      exact .step (.recordRead size) .done
  · constructor
    · intro run
      obtain ⟨_,_,range,_⟩ := normal run
      unfold DataBlocks.rangeTest at range
      split at range
      · exact (impossible range).elim
      · exact (fits (Nat.le_of_not_lt (by assumption : ¬i+t.size > (DataBlock.shared block capacity).size))).elim
    · exact fun miss => (fits miss.1).elim

def Observed (δ : Dispatch) (h final : Heap) (o : ObjectId) (i : Nat)
    (t : Element) (x : Numeric) : Prop :=
  ∃ c buf bs, h.objects o = some c ∧ c.buffer = some buf ∧
    (∃ len : bs.length = t.size, x = rawBytesToNumeric t bs δ.host.agent.littleEndian len) ∧
    ((∃ block cap, buf.data = some (.shared block cap) ∧ i + t.size ≤ cap ∧
       final = DataBlocks.emit h [⟨.read ⟨block,i,t.size⟩ true true,bs⟩]) ∨
     (∃ xs, buf.data = some (.localBytes xs) ∧ bs = (xs.drop i).take t.size ∧ final = h))

theorem observed (nt : t.noTear true = true)
    (go : Runs δ h (getValueFromBuffer o i t true .sc) final (.ok x)) :
    Observed δ h final o i t x := by
  obtain ⟨_,_,buffer,step⟩ := normal go
  obtain ⟨rfl,_,live,found⟩ := slots.mp buffer
  obtain ⟨_,block,req,more⟩ := normal step
  obtain ⟨rfl,data⟩ := needed req
  cases block
  all_goals
    obtain ⟨_,bs,get,more'⟩ := normal more
    obtain ⟨_,_,endian,decode⟩ := normal more'
    obtain ⟨_,_,agent,done⟩ := normal endian
    obtain ⟨rfl,eq⟩ := effect (HostLayer.issue_iff.mp agent)
    cases eq
    cases done
    unfold decodeElement at decode
    split at decode
    all_goals try exact (impossible decode).elim
    rename_i len
    cases decode
    refine ⟨_,_,bs,live,found,⟨len,rfl⟩,?_⟩
  case packed block =>
    obtain ⟨xs,rfl⟩ := LocalBytes.represented block
    cases get
    exact .inr ⟨_,data,rfl,rfl⟩
  case shared =>
    obtain ⟨fit,_,event⟩ := (bytes nt).mp get
    exact .inl ⟨_,_,data,fit,event⟩

theorem Observed.same (go : Observed δ h final o i t x) : final.objects = h.objects := by
  rcases go with ⟨_,_,_,_,_,_,(⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩)⟩ <;> rfl

theorem stable {α} {cmd : Waiters.Op α} {out : Outcome α}
    (step : Executes δ h (.waiter cmd) final out) : final.objects = h.objects := by
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := effect step
  rfl

theorem Witness.promise {t : Number} (wtn : Witness δ r args .«async» h final k dest t e seen) :
    ∃ cap obj, dest = .promise cap obj ∧ final.objects obj = some (ProxyAudit.empty r) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,conv,_,_,_,_,destination,enter,read,rfl⟩ := wtn
  obtain ⟨_,_,_,_,_,validate,_⟩ := conv
  have nt := (waitable.mp validate).2
  obtain ⟨_,_,cap,more⟩ := normal destination
  obtain ⟨_,obj,allocate,done⟩ := normal more
  cases done
  obtain ⟨_,rfl⟩ := Instances.alloc_iff.mp allocate
  refine ⟨_,obj,rfl,?_⟩
  have post := observed (by rcases nt with i|i <;> rw [i] <;> rfl) read
  rw [post.same,stable enter]
  exact Heap.get_set ..

end Ecma262.Runtime.AtomicsAudit
