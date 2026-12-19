module

public import Ecma262.Runtime.Sharing.Cluster

@[expose] public section

namespace Ecma262.Runtime.Sharing.Example
open Memory

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

def region : Region := ⟨0,0,1⟩
def init : MemoryEntry := ⟨.write region .init true [0],[]⟩
def store : MemoryEntry := ⟨.write region .unordered true [1],[]⟩
def load : MemoryEntry := ⟨.read region false true,[1]⟩
def payload : Payload := ⟨0,1,none,by decide⟩

/-- The wrapper can have the same local address in two different
object stores. Its prototype is in the receiving agent's own realm. -/
def address (r : Realm) : ObjectId := ⟨r.sharedArrayBufferProto.id+1⟩
def initial (r : Realm) : Heap :=
  {objects := fun o => if o = r.sharedArrayBufferProto then some (ordinaryWithSlots none []) else none
   envs := fun _ => none
   realms := fun i => if i = r.identity then some r else none}

theorem fresh (r : Realm) : (initial r).objects (address r) = none := by
  have ne : address r ≠ r.sharedArrayBufferProto := by
    intro eq
    have h := congrArg ObjectId.id eq
    simp [address] at h
  simp [initial,ne]

def producer (r : Realm) : Program Unit := do
  let obj ← ordinaryObjectCreateWithSlots (some r.sharedArrayBufferProto)
    (bufferSlotNames true false)
  let block ← createSharedByteDataBlock 1
  initializeBuffer obj {data := some block,byteLength := 1} (bufferSlotNames true false)
  setValueInBuffer obj 0 .u8 (.number .one) true .unordered (some true)

def blank (r : Realm) := (initial r).set (address r)
  (ordinaryWithSlots (some r.sharedArrayBufferProto) (bufferSlotNames true false))

def populated (r : Realm) : Heap :=
  {(blank r).set (address r) (payload.wrapper r.sharedArrayBufferProto) with
    sharedBlocks := fun i => if i = 0 then some 1 else none
    memoryEvents := [init,store]}

def dispatch (δ : Dispatch) (a : Nat) := {δ with host := {agentSignifier := a}}

theorem produce (δ : Dispatch) (r : Realm) :
    Runs (dispatch δ 0) (initial r) (producer r) (populated r) (.ok ()) := by
  refine .step (.alloc (fresh r)) (.step .canAllocate
    (.step (.newSharedBlock (blockId := 0) rfl) (.step (.recordWrite rfl) ?_)))
  have blankCell := Heap.get_set (initial r) (address r)
    (ordinaryWithSlots (some r.sharedArrayBufferProto) (bufferSlotNames true false))
  refine .step (.read blankCell) (.step (.write blankCell) ?_)
  have done := Heap.get_set (blank r) (address r) (payload.wrapper r.sharedArrayBufferProto)
  exact .step (.read done) (.step .resolve (.step .resolve
    (.step .agent (.step (.recordWrite rfl) .done))))

def consumer (r : Realm) := getValueFromBuffer (address r) 0 .u8 true .unordered (some true)
def received (r : Realm) := payload.install (initial r) (address r) r.sharedArrayBufferProto
def after (r : Realm) := {received r with memoryEvents := [load]}

theorem consume (δ : Dispatch) (r : Realm) :
    Runs (dispatch δ 1) (received r) (consumer r) (after r) (.ok (.number .one)) := by
  have held := Heap.get_set (initial r) (address r) (payload.wrapper r.sharedArrayBufferProto)
  have one : Buffer.rawBytesToNumeric .u8 [1] true rfl = .number .one := by
    exact congrArg Numeric.number (show Number.ofInt 1 = .one by decide +kernel)
  rw [← one]
  exact .step (.read held) (.step .resolve (.step .resolve
    (.step (.recordRead (chosen := [1]) rfl) .done)))

def sender (δ : Dispatch) (r : Realm) : Participant where
  dispatch := dispatch δ 0
  start := initial r
  finish := populated r
  marks := [.operation init,.operation store,.send payload]
  made := fun b => False ∨ (initial r).sharedBlocks b = none ∧
    ((populated r).sharedBlocks b).isSome = true
  empty := rfl
  initialCalls := rfl
  run := by
    have held : payload.Available (populated r) (address r) := by
      refine ⟨?_,_,Heap.get_set (blank r) (address r) (payload.wrapper r.sharedArrayBufferProto),rfl⟩
      intro i count slot
      cases i with
      | zero => cases slot; rfl
      | succ i => simp [Payload.size,payload] at slot
    exact .send (.run (events := [init,store]) .start (produce δ r) rfl) held

def recipient (δ : Dispatch) (r : Realm) (owns : r.agentSignifier = 1) : Participant where
  dispatch := dispatch δ 1
  start := initial r
  finish := after r
  marks := [.receive payload,.operation load]
  made := fun b => False ∨ (received r).sharedBlocks b = none ∧
    ((after r).sharedBlocks b).isSome = true
  empty := rfl
  initialCalls := rfl
  run := by
    have installed : Session (dispatch δ 1) (initial r) (received r) [.receive payload]
        (fun _ => False) :=
      .receive (msg := payload) (realm := r) .start (by unfold Payload.Compatible; intros; contradiction)
        (fresh r) (by simp [initial]) owns
    exact .run (events := [load]) installed (consume δ r) rfl

def pair (δ : Dispatch) (r s : Realm) (owns : s.agentSignifier = 1) : Participants
  | 0 => some (sender δ r)
  | 1 => some (recipient δ s owns)
  | _ => none

end Ecma262.Runtime.Sharing.Example
