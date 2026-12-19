module

public import Ecma262.Runtime.AtomicModification.Closure
public import Ecma262.Runtime.DataBlocks.Local
public import Ecma262.Runtime.Conventions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AtomicModification
open Buffer Memory DataBlocks

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {δ : Dispatch} {h h' : Heap} {o : ObjectId} {cell : Cell} {slots : BufferSlots}
    {r : Region} {payload expect : Bytes} {op : ModifyBytes}
    {answer : Outcome α} {block cap i n : Nat}

def exchange (r : Region) (expected payload old : Bytes) : MemoryEntry :=
  ⟨if old = expected then .rmw r payload (fun _ new => new) else .read r true true,old⟩

private def Effect (δ : Dispatch) (h h' : Heap) {α : Type} (cmd : Command α)
    (out : Outcome α) : Prop :=
  match cmd with
  | .agent => h' = h ∧ out = .ok δ.host.agent
  | .read o => ∃ c, h.objects o = some c ∧ h' = h ∧ out = .ok c
  | .write o c => h' = h.set o c ∧ out = .ok ()
  | .resolve slot => ∃ v, slot = some v ∧ h' = h ∧ out = .ok v
  | .recordRMW r bs f =>
    ∃ old : Bytes, old.length = r.size ∧ bs.length = r.size ∧
      h' = emit h [⟨.rmw r bs f,old⟩] ∧ out = .ok old
  | .compareExchange r e bs =>
    ∃ old : Bytes, old.length = r.size ∧ e.length = r.size ∧ bs.length = r.size ∧
      h' = emit h [exchange r e bs old] ∧ out = .ok old
  | _ => True

private theorem effect {cmd : Command α} (exec : Executes δ h cmd h' answer) :
    Effect δ h h' cmd answer := by
  cases exec <;> try exact True.intro
  case agent => exact ⟨rfl,rfl⟩
  case read live => exact ⟨_,live,rfl,rfl⟩
  case write => exact ⟨rfl,rfl⟩
  case resolve => exact ⟨_,rfl,rfl,rfl⟩
  case recordRMW a b => exact ⟨_,a,b,rfl,rfl⟩
  case compareExchange a b c => exact ⟨_,a,b,c,rfl,rfl⟩

theorem settings {k : AgentSettings → Program α} :
    Runs δ h (Program.bind agentSettings k) h' answer ↔ Runs δ h (k δ.host.agent) h' answer := by
  constructor
  · intro run
    cases run with
    | step exec rest =>
      obtain ⟨rfl,rfl⟩ := effect exec
      exact rest
  · exact fun rest => .step .agent rest

theorem resolve {slot : Option β} {v : β} {k : β → Program α} (present : slot = some v) :
    Runs δ h (Program.bind (required slot) k) h' answer ↔ Runs δ h (k v) h' answer := by
  subst slot
  constructor
  · intro run
    cases run with
    | step exec rest =>
      obtain ⟨_,eq,rfl,rfl⟩ := effect exec
      cases eq
      exact rest
  · exact fun rest => .step .resolve rest

theorem buffer {k : BufferSlots → Program α} (live : h.objects o = some cell)
    (found : cell.buffer = some slots) :
    Runs δ h (Program.bind (bufferSlots o) k) h' answer ↔ Runs δ h (k slots) h' answer := by
  constructor
  · intro run
    cases run with
    | step exec rest =>
      obtain ⟨_,eq,rfl,rfl⟩ := effect exec
      cases Option.some.inj (eq.symm.trans live)
      exact (resolve found).mp rest
  · exact fun rest => .step (.read live) ((resolve found).mpr rest)

theorem record_iff {k : Bytes → Program α} :
    Runs δ h (Program.bind (.issue (.recordRMW r payload op)) k) h' answer ↔
      ∃ old : Bytes, old.length = r.size ∧ payload.length = r.size ∧
        Runs δ (emit h [⟨.rmw r payload op,old⟩]) (k old) h' answer := by
  constructor
  · intro run
    cases run with
    | step exec rest =>
      obtain ⟨old,a,b,rfl,rfl⟩ := effect exec
      exact ⟨old,a,b,rest⟩
  · rintro ⟨old,a,b,rest⟩
    exact .step (.recordRMW a b) rest

theorem compare_iff (limit : i + n ≤ cap) :
    Runs δ h (atomicCompareExchangeInSharedBlock (.shared block cap) i n expect payload) h' out ↔
      ∃ old : Bytes, old.length = n ∧ expect.length = n ∧ payload.length = n ∧
        h' = emit h [exchange ⟨block,i,n⟩ expect payload old] ∧ out = .ok old := by
  change Runs δ h (do
      rangeTest (.shared block cap) i n
      Program.issue (.compareExchange ⟨block,i,n⟩ expect payload)) h' out ↔ _
  rw [in_range (b := .shared block cap) limit]
  constructor
  · intro run
    cases run with
    | step exec rest =>
      cases rest
      exact effect exec
  · rintro ⟨old,a,b,c,rfl,rfl⟩
    exact .step (.compareExchange (r := ⟨block,i,n⟩) a b c) .done

theorem update {k : Unit → Program α} (live : h.objects o = some cell) :
    Runs δ h (Program.bind (setBufferSlots o slots) k) h' answer ↔
      Runs δ (h.set o {cell with buffer := some slots}) (k ()) h' answer := by
  constructor
  · intro run
    cases run with
    | step read rest =>
      obtain ⟨_,eq,rfl,rfl⟩ := effect read
      cases Option.some.inj (eq.symm.trans live)
      cases rest with
      | step write more =>
        obtain ⟨rfl,rfl⟩ := effect write
        exact more
  · exact fun run => .step (.read live) (.step (.write live) run)

variable {t : Element} {v : Numeric} {b : DataBlock} {xs : Bytes} {agent : AgentSettings}

def encoded (a : AgentSettings) (compatible : t.compatible v) : Bytes :=
  numericToRawBytes a.nan 0 t v a.littleEndian compatible

theorem encoded_length (compatible : t.compatible v) :
    (encoded agent compatible).length = t.size := raw_size ..

theorem encode (compatible : t.compatible v) :
    encodeElement agent t v agent.littleEndian = .done (encoded agent compatible) := by
  cases v <;> simp only [Element.compatible] at compatible <;>
    simp only [encodeElement,dite_eq_left compatible] <;> rfl

theorem decode (s : xs.length = t.size) (le : Bool) :
    decodeElement t xs le = .done (rawBytesToNumeric t xs le s) := by
  simp only [decodeElement,dite_eq_left s]; rfl

private def modify (o : ObjectId) (slots : BufferSlots) (b : DataBlock)
    (i : Nat) (t : Element) (op : ModifyBytes) (bytes : Bytes) (le : Bool) : Program Numeric :=
  match b with
  | .shared id _ => do
    decodeElement t (← Program.issue (.recordRMW ⟨id,i,t.size⟩ bytes op)) le
  | .packed ys => do
    let old := ys.slice i t.size
    let changed := op old bytes
    if changed.length ≠ t.size then return ← required none
    setBufferSlots o {slots with data := some (.packed (ys.replace i changed))}
    decodeElement t old le

private theorem operation (live : h.objects o = some cell) (found : cell.buffer = some slots)
    (data : slots.data = some b) (range : i + t.size ≤ b.size) (compatible : t.compatible v) :
    Runs δ h (getModifySetValueInBuffer o i t v op) h' out ↔
      Runs δ h (modify o slots b i t op (encoded δ.host.agent compatible) δ.host.agent.littleEndian) h' out := by
  unfold getModifySetValueInBuffer
  simp only [bind]
  rw [buffer live found,resolve data]
  change Runs δ h (Program.bind (rangeTest b i t.size) _) h' out ↔ _
  rw [in_range range]
  change Runs δ h (Program.bind agentSettings _) h' out ↔ _
  rw [settings,encode compatible]
  cases b <;> rfl

theorem shared_iff (live : h.objects o = some cell) (found : cell.buffer = some slots)
    (data : slots.data = some (.shared block cap)) (range : i + t.size ≤ cap)
    (compatible : t.compatible v) :
    Runs δ h (getModifySetValueInBuffer o i t v op) h' out ↔
      ∃ (old : Bytes) (s : old.length = t.size),
        h' = emit h [⟨.rmw ⟨block,i,t.size⟩ (encoded δ.host.agent compatible) op,old⟩] ∧
        out = .ok (rawBytesToNumeric t old δ.host.agent.littleEndian s) := by
  rw [operation live found data range compatible]
  simp only [modify,bind]
  rw [record_iff]
  constructor
  · rintro ⟨old,s,_,run⟩
    rw [decode s] at run
    cases run
    exact ⟨old,s,rfl,rfl⟩
  · rintro ⟨old,s,rfl,rfl⟩
    refine ⟨old,s,encoded_length compatible,?_⟩
    rw [decode s]
    exact .done

theorem slice_size (range : i + n ≤ xs.length) : ((xs.drop i).take n).length = n := by
  simp only [List.length_take,List.length_drop]
  omega

theorem local_iff (live : h.objects o = some cell) (found : cell.buffer = some slots)
    (data : slots.data = some (.localBytes xs)) (range : i + t.size ≤ xs.length)
    (compatible : t.compatible v) (kind : Kind) :
    let old := (xs.drop i).take t.size
    let changed := kind.modifier t δ.host.agent old (encoded δ.host.agent compatible)
    let updated := {slots with data := some (.localBytes (replaceBytes xs i changed))}
    Runs δ h (getModifySetValueInBuffer o i t v (kind.modifier t δ.host.agent)) h' out ↔
      h' = h.set o {cell with buffer := some updated} ∧
      out = .ok (rawBytesToNumeric t old δ.host.agent.littleEndian (slice_size range)) := by
  intro old changed updated
  have length : changed.length = t.size := size (slice_size range) (encoded_length compatible)
  rw [operation live found data range compatible]
  simp only [modify,bind,LocalBytes.slice,LocalBytes.view_load]
  unfold changed old at length
  simp only [length,ne_eq,not_true_eq_false,ite_false]
  change Runs δ h (Program.bind (setBufferSlots o updated)
    (fun _ => decodeElement t old δ.host.agent.littleEndian)) h' out ↔ _
  rw [update live,decode (slice_size range)]
  constructor
  · intro r; cases r; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

/-- The compareExchange algorithm captures the block before either
coercion. If resize replaced that block, use its retained generation. -/
def AtGeneration (s : BufferSlots) (g : Nat) (bs : Bytes) : Prop :=
  if g = s.retired.length then s.data = some (.localBytes bs) else s.retired[g]? = some bs

def changeGeneration (s : BufferSlots) (g : Nat) (bs : Bytes) : BufferSlots :=
  if g = s.retired.length then {s with data := some (.localBytes bs)}
  else {s with retired := s.retired.set g bs}

theorem local_compare_iff {generation : Nat} (live : h.objects o = some cell)
    (found : cell.buffer = some slots) (data : AtGeneration slots generation xs) :
    let old := (xs.drop i).take n
    let next := changeGeneration slots generation (replaceBytes xs i payload)
    Runs δ h (compareExchangeLocal o generation i n expect payload) h' out ↔
      h' = (if old = expect then h.set o {cell with buffer := some next} else h) ∧ out = .ok old := by
  intro old next
  have reduced : Runs δ h (compareExchangeLocal o generation i n expect payload) h' out ↔
      Runs δ h (if old = expect then (do setBufferSlots o next; return old) else pure old) h' out := by
    unfold compareExchangeLocal
    simp only [bind]
    rw [buffer live found]
    unfold AtGeneration at data
    by_cases cur : generation = slots.retired.length
    · rw [ite_eq_left cur] at data
      simp only [cur,ite_true,next,changeGeneration]
      rw [resolve data]
      simp only [old,byteListEqual,decide_eq_true_eq]; rfl
    · rw [ite_eq_right cur] at data
      simp only [cur,ite_false,next,changeGeneration]
      rw [resolve data]
      simp only [old,byteListEqual,decide_eq_true_eq]
  rw [reduced]
  split
  · simp only [bind]
    rw [update live]
    constructor
    · intro r; cases r; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done
  · constructor
    · intro r; cases r; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done

theorem resolved {slot : Option β} {k : β → Program α} :
    Runs δ h (Program.bind (required slot) k) h' answer ↔
      ∃ b, slot = some b ∧ Runs δ h (k b) h' answer := by
  constructor
  · intro run
    cases run with
    | step exec rest =>
      obtain ⟨_,eq,rfl,rfl⟩ := effect exec
      exact ⟨_,eq,rest⟩
  · rintro ⟨b,eq,rest⟩; exact (resolve eq).mpr rest

theorem buffer_iff {k : BufferSlots → Program α} :
    Runs δ h (Program.bind (bufferSlots o) k) h' answer ↔
      ∃ c s, h.objects o = some c ∧ c.buffer = some s ∧ Runs δ h (k s) h' answer := by
  constructor
  · intro run
    cases run with
    | step exec rest =>
      obtain ⟨_,eq,rfl,rfl⟩ := effect exec
      obtain ⟨_,found,done⟩ := (resolved (k := k)).mp rest
      exact ⟨_,_,eq,found,done⟩
  · rintro ⟨c,s,live,found,rest⟩; exact (buffer live found).mpr rest

private theorem range_of_run {k : Unit → Program α}
    (run : Runs δ h (Program.bind (rangeTest b i n) k) h' answer) : i + n ≤ b.size := by
  unfold rangeTest at run
  split at run
  · cases run with
    | step exec _ => obtain ⟨_,eq,_⟩ := effect exec; contradiction
  · omega

theorem accessible (run : Runs δ h (getModifySetValueInBuffer o i t v op) h' out) :
    ∃ c s b, h.objects o = some c ∧ c.buffer = some s ∧ s.data = some b ∧ i + t.size ≤ b.size := by
  unfold getModifySetValueInBuffer at run
  simp only [bind] at run
  obtain ⟨c,s,live,found,run⟩ := buffer_iff.mp run
  obtain ⟨b,data,run⟩ := resolved.mp run
  exact ⟨c,s,b,live,found,data,range_of_run run⟩

theorem compare_range
    (run : Runs δ h (atomicCompareExchangeInSharedBlock (.shared block cap) i n expect payload) h' out) :
    i + n ≤ cap := by
  change Runs δ h (Program.bind (rangeTest (.shared block cap) i n)
    (fun _ => Program.issue (.compareExchange ⟨block,i,n⟩ expect payload))) h' out at run
  exact range_of_run run

theorem captured_block {g : Nat}
    (run : Runs δ h (compareExchangeLocal o g i n expect payload) h' out) :
    ∃ c s bs, h.objects o = some c ∧ c.buffer = some s ∧ AtGeneration s g bs := by
  unfold compareExchangeLocal at run
  simp only [bind] at run
  obtain ⟨c,s,live,found,run⟩ := buffer_iff.mp run
  refine ⟨c,s,?_⟩
  split at run
  · rename_i cur
    obtain ⟨data,eq,run⟩ := resolved.mp run
    cases data with
    | packed block =>
      obtain ⟨bs,rfl⟩ := LocalBytes.represented block
      exact ⟨bs,live,found,by rwa [AtGeneration,ite_eq_left cur]⟩
    | shared =>
      cases run with
      | step exec _ => obtain ⟨_,bad,_⟩ := effect exec; contradiction
  · rename_i retired
    obtain ⟨bs,eq,_⟩ := resolved.mp run
    exact ⟨bs,live,found,by rwa [AtGeneration,ite_eq_right retired]⟩

end Ecma262.Runtime.AtomicModification
