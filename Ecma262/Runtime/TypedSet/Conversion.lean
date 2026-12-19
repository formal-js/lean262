module

public import Ecma262.Runtime.TypedSet.Effects

@[expose] public section

namespace Ecma262.Runtime.TypedSet
open ReferenceRecords Buffer Memory
open DataBlocks (emit)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {h mid f : Heap} {src dst : ObjectId} {a b i : Nat}
    {t u : Element} {sc dc : Cell} {s d : BufferSlots} {reader writer inCap outCap : Nat}
    {bytes : Bytes} {v : Numeric}

theorem encoded (ok : t.compatible v) :
    encode δ t v =
      success (numericToRawBytes δ.host.agent.nan 0 t v δ.host.agent.littleEndian ok) := by
  cases v <;> simp only [Element.compatible] at ok <;> simp only [encode,dite_eq_left ok]

def convertedValue (δ : Dispatch) (t : Element) (bytes : Bytes) (size : bytes.length = t.size) :=
  rawBytesToNumeric t bytes δ.host.agent.littleEndian size

def outputBytes (δ : Dispatch) (t u : Element) (same : t.big = u.big)
    (bytes : Bytes) (size : bytes.length = t.size) :=
  numericToRawBytes δ.host.agent.nan 0 u (convertedValue δ t bytes size)
    δ.host.agent.littleEndian (compatible same bytes _ size)

theorem output_size (same : t.big = u.big) (size : bytes.length = t.size) :
    (outputBytes δ t u same bytes size).length = u.size :=
  raw_size _ _ _ _ _ _

theorem shared_load (source : h.objects src = some sc) (slot : sc.buffer = some s)
    (data : s.data = some (.shared reader inCap)) (inside : a + t.size ≤ inCap)
    (size : bytes.length = t.size) :
    load δ src a t h (emit h [⟨.read ⟨reader,a,t.size⟩ false (t.noTear false),bytes⟩])
      (.ok (convertedValue δ t bytes size)) := by
  refine .inl ⟨h,s,buffer_ok.mpr ⟨rfl,_,source,slot⟩,
    .inl ⟨h,.shared reader inCap,by rw [data]; exact ⟨rfl,rfl⟩,
      .inl ⟨emit h [⟨.read ⟨reader,a,t.size⟩ false (t.noTear false),bytes⟩],bytes,?_,?_⟩⟩⟩
  · rw [bytesAt,range,ite_eq_right (show ¬ a + t.size > (DataBlock.shared reader inCap).size
      from Nat.not_lt.mpr inside)]
    exact .inl ⟨h,(),⟨rfl,rfl⟩,_,size,rfl,rfl⟩
  · rw [decode,dite_eq_left size]
    exact ⟨rfl,rfl⟩

theorem shared_store (target : h.objects dst = some dc) (slot : dc.buffer = some d)
    (data : d.data = some (.shared writer outCap)) (inside : b + t.size ≤ outCap)
    (ok : t.compatible v) :
    let result := numericToRawBytes δ.host.agent.nan 0 t v δ.host.agent.littleEndian ok
    store δ dst b t v h (emit h [⟨.write ⟨writer,b,t.size⟩ .unordered (t.noTear false) result,[]⟩])
      (.ok ()) := by
  intro result
  refine .inl ⟨h,d,buffer_ok.mpr ⟨rfl,_,target,slot⟩,
    .inl ⟨h,.shared writer outCap,by rw [data]; exact ⟨rfl,rfl⟩,?_⟩⟩
  simp only [range]
  rw [ite_eq_right (show ¬ b + t.size > (DataBlock.shared writer outCap).size
    from Nat.not_lt.mpr inside),followed_success,encoded ok,followed_success]
  exact ⟨raw_size _ _ _ _ _ _,rfl,rfl⟩

/-- One iteration of the different-type branch. The raw read and
write have independently determined widths and no-tear flags, and
the conversion column of the destination table describes the result. -/
theorem converted_pair (source : h.objects src = some sc) (sSlot : sc.buffer = some s)
    (sData : s.data = some (.shared reader inCap))
    (target : h.objects dst = some dc) (dSlot : dc.buffer = some d)
    (dData : d.data = some (.shared writer outCap))
    (input : a+i*t.size+t.size ≤ inCap) (output : b+i*u.size+u.size ≤ outCap)
    (same : t.big = u.big) (size : bytes.length = t.size) (cfg : RealmOptions) :
    let raw := outputBytes δ t u same bytes size
    let read : MemoryEntry := ⟨.read ⟨reader,a+i*t.size,t.size⟩ false (t.noTear false),bytes⟩
    let write : MemoryEntry := ⟨.write ⟨writer,b+i*u.size,u.size⟩ .unordered (u.noTear false) raw,[]⟩
    move δ src dst a b t u i h (emit h [read,write]) (.ok ()) ∧
      TypedConstructors.operation cfg (typedValue (convertedValue δ t bytes size)) u =
        .done (rawBytesToNumeric u raw δ.host.agent.littleEndian (output_size same size)) := by
  intro raw read write
  refine ⟨?_,conversion same bytes size δ.host.agent cfg⟩
  rw [show [read,write] = [read] ++ [write] by rfl,← DataBlocks.emit_add]
  exact .inl ⟨_,_,shared_load source sSlot sData input size,
    shared_store (h := emit h [read]) target dSlot dData output (compatible same bytes _ size)⟩

end Ecma262.Runtime.TypedSet
