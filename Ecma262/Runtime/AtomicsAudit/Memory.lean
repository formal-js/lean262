module

public import Ecma262.Runtime.AtomicsAudit.Read
public import Ecma262.Runtime.AtomicModification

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
open AtomicModification (Kind Prepared Compared encoded compareBytes)
variable {o : ObjectId} {i : Nat} {t : Element} {x : Numeric}

theorem Installed.modify (kind : AtomicModification.Kind) (installed : Installed r h)
    (link : Link r h (.main kind.method) fn) :
    Runs dispatch h (publicCall r (.main kind.method) args) final (.ok v) ↔
      ∃ stop mid a n raw, Prepared dispatch r args (enter h r fn) mid a n ∧
        Runs dispatch mid (getModifySetValueInBuffer a.view.buffer a.index a.view.element n
          (kind.modifier a.view.element host.agent)) stop (.ok raw) ∧ v = typedValue raw ∧
        final = {stop with contexts := h.contexts} := by
  rw [installed.success link]
  simp only [program,AtomicModification.method_iff]
  constructor
  · rintro ⟨_,⟨_,_,_,_,p,go,ret⟩,back⟩
    exact ⟨_,_,_,_,_,p,go,ret,back⟩
  · rintro ⟨_,_,_,_,_,p,go,ret,back⟩
    exact ⟨_,⟨_,_,_,_,p,go,ret⟩,back⟩

theorem Installed.compareExchange (installed : Installed r h)
    (link : Link r h (.main .compareExchange) fn) :
    Runs dispatch h (publicCall r (.main .compareExchange) args) final (.ok v) ↔
    ∃ stop mid a s e n b, ∃ (p : Compared dispatch r args (enter h r fn) mid a s e n)
      (old : Bytes) (width : old.length = a.view.element.size),
      s.data = some b ∧
      Runs dispatch mid (compareBytes a s b (encoded host.agent p.compatible.1)
        (encoded host.agent p.compatible.2)) stop (.ok old) ∧
      v = typedValue (rawBytesToNumeric a.view.element old host.agent.littleEndian width) ∧
      final = {stop with contexts := h.contexts} := by
  rw [installed.success link]
  simp only [program,AtomicModification.compare_method_iff]
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,p,_,_,data,go,ret⟩,back⟩
    exact ⟨_,_,_,_,_,_,_,p,_,_,data,go,ret,back⟩
  · rintro ⟨_,_,_,_,_,_,_,p,_,_,data,go,ret,back⟩
    exact ⟨_,⟨_,_,_,_,_,_,p,_,_,data,go,ret⟩,back⟩

theorem observed_iff (nt : t.noTear true = true) :
    Runs δ h (getValueFromBuffer o i t true .sc) final (.ok x) ↔ Observed δ h final o i t x := by
  refine ⟨observed nt,?_⟩
  rintro ⟨c,buf,bs,live,found,⟨width,rfl⟩,data⟩
  unfold getValueFromBuffer
  simp only [Bind.bind]
  rw [AtomicModification.buffer live found]
  rcases data with ⟨_,_,shared,limit,rfl⟩ | ⟨_,localData,rfl,rfl⟩
  · rw [AtomicModification.resolve shared]
    apply Runs.bind_normal ((bytes nt).mpr ⟨limit,width,rfl⟩)
    apply Runs.bind_normal (show Runs δ _ agentLittleEndian _ (.ok δ.host.agent.littleEndian)
      from .step .agent .done)
    rw [AtomicModification.decode width]
    exact .done
  · rw [AtomicModification.resolve localData]
    apply Runs.bind_normal .done
    apply Runs.bind_normal (show Runs δ _ agentLittleEndian _ (.ok δ.host.agent.littleEndian)
      from .step .agent .done)
    simp only [LocalBytes.slice,LocalBytes.view_load]
    rw [AtomicModification.decode width]
    exact .done

theorem Installed.load (installed : Installed r h) (link : Link r h (.main .load) fn) :
    Runs dispatch h (publicCall r (.main .load) args) final (.ok v) ↔
    ∃ stop m mid a x,
      Runs dispatch (enter h r fn) (validateAtomicAccessOnIntegerTypedArray r
        (argument args 0) (argument args 1)) m (.ok a) ∧
      Runs dispatch m (revalidateAtomicAccess a) mid (.ok ()) ∧
      Observed dispatch mid stop a.view.buffer a.index a.view.element x ∧
      v = typedValue x ∧ final = {stop with contexts := h.contexts} := by
  rw [installed.success link]
  constructor
  · rintro ⟨_,body,back⟩
    obtain ⟨_,_,check,a⟩ := normal body
    obtain ⟨_,_,recheck,b⟩ := normal a
    obtain ⟨_,_,read,done⟩ := normal b
    cases done
    exact ⟨_,_,_,_,_,check,recheck,observed (AtomicModification.integer check) read,rfl,back⟩
  · rintro ⟨_,_,_,_,_,check,recheck,seen,rfl,back⟩
    exact ⟨_,check.bind_normal (recheck.bind_normal
      (((observed_iff (AtomicModification.integer check)).mpr seen).bind_normal .done)),back⟩

def Written (h final : Heap) (o : ObjectId) (i n : Nat) (payload : Bytes) :=
  ∃ c buf, h.objects o = some c ∧ c.buffer = some buf ∧
    ((∃ block cap, buf.data = some (.shared block cap) ∧ i + n ≤ cap ∧
       final = DataBlocks.emit h [⟨.write ⟨block,i,n⟩ .sc true payload,[]⟩]) ∨
     (∃ xs, buf.data = some (.localBytes xs) ∧ i + n ≤ xs.length ∧
       final = h.set o {c with buffer := some {buf with
         data := some (.localBytes (replaceBytes xs i payload))}}))

theorem store_iff (nt : t.noTear true = true) (fits : t.compatible x) :
    Runs δ h (setValueInBuffer o i t x true .sc) final (.ok ()) ↔
      Written h final o i t.size (encoded δ.host.agent fits) := by
  unfold setValueInBuffer
  simp only [Bind.bind,Option.getD_none,AtomicModification.buffer_iff,AtomicModification.resolved]
  constructor
  · rintro ⟨c,buf,live,found,b,data,go⟩
    obtain ⟨_,_,range,a⟩ := normal go
    change Runs _ _ (DataBlocks.rangeTest b i t.size) _ _ at range
    unfold DataBlocks.rangeTest at range
    split at range
    case isTrue => exact (impossible range).elim
    rename_i limit
    cases range
    rw [AtomicModification.settings,AtomicModification.encode fits] at a
    refine ⟨c,buf,live,found,?_⟩
    cases b with
    | shared block cap =>
      simp only [isSeqCst,nt,Bool.true_and] at a
      obtain ⟨_,rfl,_⟩ := DataBlocks.evidence (HostLayer.issue_iff.mp a)
      exact .inl ⟨_,_,data,Nat.le_of_not_lt limit,rfl⟩
    | packed block =>
      obtain ⟨xs,rfl⟩ := LocalBytes.represented block
      let update := {buf with data := some (.localBytes (replaceBytes xs i (encoded δ.host.agent fits)))}
      have go : Runs δ h (do setBufferSlots o update; return ()) final (.ok ()) := by
        exact Runs.bind_normal a .done
      simp only [Bind.bind,AtomicModification.update live] at go
      cases go
      exact .inr ⟨_,data,Nat.le_of_not_lt limit,rfl⟩
  · rintro ⟨c,buf,live,found,(⟨_,_,data,limit,rfl⟩|⟨xs,data,limit,rfl⟩)⟩
    · refine ⟨_,_,live,found,_,data,?_⟩
      apply Runs.bind_normal (p := DataBlocks.rangeTest _ i t.size)
        (by rw [DataBlocks.in_range limit]; exact .done)
      rw [AtomicModification.settings,AtomicModification.encode fits]
      simp only [isSeqCst,nt,Bool.true_and]
      exact .step (.recordWrite (AtomicModification.encoded_length fits)) .done
    · refine ⟨_,_,live,found,_,data,?_⟩
      apply Runs.bind_normal (p := DataBlocks.rangeTest _ i t.size)
        (by rw [DataBlocks.in_range limit]; exact .done)
      rw [AtomicModification.settings,AtomicModification.encode fits]
      exact .step (.read live) (.step (.write live) .done)

/-- Atomics.store returns the coerced numeric value, even if the byte
representation reduced it modulo the element width. -/
theorem Installed.store (installed : Installed r h) (link : Link r h (.main .store) fn) :
    Runs dispatch h (publicCall r (.main .store) args) final (.ok v) ↔
    ∃ stop mid a n, ∃ prep : Prepared dispatch r args (enter h r fn) mid a n,
      Written mid stop a.view.buffer a.index a.view.element.size (encoded host.agent prep.compatible) ∧
      v = typedValue n ∧ final = {stop with contexts := h.contexts} := by
  rw [installed.success link]
  constructor
  · rintro ⟨stop,body,back⟩
    obtain ⟨_,a,check,b⟩ := normal body
    obtain ⟨_,n,coerce,c⟩ := normal b
    obtain ⟨mid,_,recheck,d⟩ := normal c
    obtain ⟨_,_,store,done⟩ := normal d
    cases done
    have p : Prepared dispatch r args (enter h r fn) mid a n :=
      ⟨_,_,check,coerce,recheck⟩
    exact ⟨_,_,_,_,p,(store_iff p.integer p.compatible).mp store,rfl,back⟩
  · rintro ⟨_,_,_,_,p,write,rfl,back⟩
    obtain ⟨_,_,check,coerce,recheck⟩ := p.steps
    exact ⟨_,check.bind_normal (coerce.bind_normal (recheck.bind_normal
      (((store_iff p.integer p.compatible).mpr write).bind_normal .done))),back⟩

end Ecma262.Runtime.AtomicsAudit
