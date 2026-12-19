module

public import Ecma262.Runtime.ArrayBuffer
public import Ecma262.Runtime.MemoryTrace
public import Ecma262.Runtime.History
public import Ecma262.Memory.Agents

@[expose] public section

namespace Ecma262.Runtime.Sharing
open Memory

/-- A description consisting only of the backing identities and capacities.
The wrapper, prototype, properties, and private elements are agent-local.
The byte length of a growable buffer resides in a second shared block. -/
structure Payload where
  data : Nat
  capacity : Nat
  lengthBlock : Option Nat
  separate : lengthBlock ≠ some data
  deriving DecidableEq

namespace Payload
variable {msg : Payload} {h : Heap} {obj : ObjectId} {proto : ObjectId}

def slots (msg : Payload) : BufferSlots :=
  let data := some (DataBlock.shared msg.data msg.capacity)
  match msg.lengthBlock with
  | none => {data,byteLength := msg.capacity}
  | some length => {data,byteLengthBlock := some (.shared length 8),
                    maxByteLength := some msg.capacity}

def size (msg : Payload) (block : Nat) : Option Nat :=
  if block = msg.data then some msg.capacity
  else if msg.lengthBlock = some block then some 8
  else none

theorem data_size (msg : Payload) : msg.size msg.data = some msg.capacity := by simp [size]

theorem length_size (eq : msg.lengthBlock = some block) : msg.size block = some 8 := by
  have ne : block ≠ msg.data := fun same => msg.separate (eq.trans (congrArg some same))
  simp [size,ne,eq]

def Holds (msg : Payload) (h : Heap) :=
  ∀ block count, msg.size block = some count → h.sharedBlocks block = some count

def Available (msg : Payload) (h : Heap) (obj : ObjectId) :=
  msg.Holds h ∧ ∃ c, h.objects obj = some c ∧ c.buffer = some msg.slots

/-- Import is compatible with previous aliases of either block. A
different capacity for an already known identity is excluded. -/
def Compatible (msg : Payload) (h : Heap) :=
  ∀ block count prior, msg.size block = some count → h.sharedBlocks block = some prior →
    prior = count

def wrapper (msg : Payload) (proto : ObjectId) : Cell :=
  let names := bufferSlotNames true msg.lengthBlock.isSome
  let obj := ordinaryWithSlots (some proto) names
  {obj.initializeSlots names with buffer := some msg.slots}

def install (msg : Payload) (h : Heap) (obj proto : ObjectId) : Heap :=
  {h.set obj (msg.wrapper proto) with
    sharedBlocks := fun i => msg.size i <|> h.sharedBlocks i}

theorem available (msg : Payload) (h : Heap) (obj proto : ObjectId) :
    msg.Available (msg.install h obj proto) obj := by
  refine ⟨fun i n eq => ?_,_,Heap.get_set _ _ _,rfl⟩
  simp [install,eq]

theorem old_block (ok : msg.Compatible h) (prior : h.sharedBlocks i = some n) :
    (msg.install h obj proto).sharedBlocks i = some n := by
  simp only [install]
  cases eq : msg.size i with
  | none => exact prior
  | some m => rw [ok i _ _ eq prior]; rfl

theorem other (ne : i ≠ obj) : (msg.install h obj proto).objects i = h.objects i := by
  simp [install,Heap.set,ne]

theorem shared (msg : Payload) :
    msg.slots.isShared = true ∧ msg.slots.detached = false ∧
    msg.slots.growable = msg.lengthBlock.isSome ∧
    msg.slots.data = some (.shared msg.data msg.capacity) := by
  unfold slots
  cases msg.lengthBlock <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem backing (ok : msg.Available h obj) :
    h.sharedBlocks msg.data = some msg.capacity ∧
    ∀ i, msg.lengthBlock = some i → h.sharedBlocks i = some 8 :=
  ⟨ok.1 _ _ msg.data_size,fun _ eq => ok.1 _ _ (length_size eq)⟩

theorem read_slots (ok : msg.Available h obj) (δ : Dispatch) :
    Runs δ h (bufferSlots obj) h (.ok msg.slots) := by
  obtain ⟨_,_,read,eq⟩ := ok
  refine .step (.read read) ?_
  simp only [Program.bind,eq]
  exact .step .resolve .done

theorem fixed (ok : msg.Available h obj) (fixed : msg.lengthBlock = none)
    (δ : Dispatch) (order : Order) :
    Runs δ h (arrayBufferByteLength obj order) h (.ok msg.capacity) := by
  unfold arrayBufferByteLength
  apply Runs.bind_normal (read_slots ok δ)
  simp only [slots,fixed]
  exact .done

end Payload
end Ecma262.Runtime.Sharing
