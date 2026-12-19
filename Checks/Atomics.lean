import Ecma262.Runtime.Atomics
import Ecma262.Runtime.MemoryTrace

namespace Checks.Atomics
open Ecma262 Ecma262.Runtime Ecma262.Memory

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

theorem four_always_lock_free (agent : AgentSettings) : isLockFree agent (.finite 4) := rfl

theorem arithmetic_wrap :
    atomicArithmetic false .u8 {} [255] [1] = [0] ∧
    atomicArithmetic true .i8 {} [128] [1] = [127] ∧
    atomicArithmetic false .u16 {littleEndian := false} [1,255] [0,1] = [2,0] ∧
    atomicArithmetic false .i64 {} [255,255,255,255,255,255,255,127] [1,0,0,0,0,0,0,0] =
      [0,0,0,0,0,0,0,128] := by decide +kernel

theorem cas_success (δ : Dispatch) (h : Heap) (block : Nat) :
    Runs δ h (atomicCompareExchangeInSharedBlock (.shared block 4) 1 2 [1,2] [9,8])
      {h with memoryEvents := h.memoryEvents ++
        [⟨.rmw ⟨block,1,2⟩ [9,8] (fun _ y => y), [1,2]⟩]} (.ok [1,2]) :=
  .step (.compareExchange (chosen := [1,2]) rfl rfl rfl) .done

theorem cas_miss (δ : Dispatch) (h : Heap) (block : Nat) :
    Runs δ h (atomicCompareExchangeInSharedBlock (.shared block 4) 1 2 [1,2] [9,8])
      {h with memoryEvents := h.memoryEvents ++
        [⟨.read ⟨block,1,2⟩ true true, [1,3]⟩]} (.ok [1,3]) :=
  .step (.compareExchange (chosen := [1,3]) rfl rfl rfl) .done

def resized (old : Bytes) : Cell :=
  {base := Ordinary.create none, buffer := some {data := some (.localBytes [7,8]), byteLength := 2, maxByteLength := some 4, retired := [old]}}

theorem captured_before_resize (δ : Dispatch) (h : Heap) (o : ObjectId)
    (found : h.objects o = some (resized [42])) :
    Runs δ h (compareExchangeLocal o 0 0 1 [42] [5])
      (h.set o (resized [5])) (.ok [42]) :=
  .step (.read found) (.step .resolve (.step .resolve (.step (.read found) (.step (.write found) .done))))

/-- A real allocation/read trace, with both event occurrences retained. -/
def initializedByte : Program Bytes := do
  let b ← createSharedByteDataBlock 1
  getRawBytesFromSharedBlock b 0 .u8 true .unordered

def location : Region := ⟨0,0,1⟩
def initEvent : Event := .write location .init true [0]
def readEvent : Event := .read location false true
def events : List MemoryEntry := [⟨initEvent,[]⟩,⟨readEvent,[0]⟩]
def initial : Heap := {objects := fun _ => none, envs := fun _ => none}
def finalHeap : Heap := {initial with memoryEvents := events, sharedBlocks := fun i => if i = 0 then some 1 else none}

def byteRun (δ : Dispatch) : AgentRun where
  resultType := Bytes
  dispatch := {δ with host := {}}
  start := initial
  finish := finalHeap
  program := initializedByte
  result := .ok [0]
  empty := rfl
  initialCalls := rfl
  evaluates := by
    exact .step .canAllocate (.step (.newSharedBlock (blockId := 0) rfl)
      (.step (.recordWrite rfl) (.step (.recordRead (chosen := [0]) rfl) .done)))

def execution : Execution Bool where
  event := fun b => if b then readEvent else initEvent
  agent := fun _ => 0
  index := Bool.toNat
  unique := by intro a b _ h; cases a <;> cases b <;> simp_all
  initial := by
    intro a i lt
    cases a <;> simp at lt
    exact ⟨false,rfl,lt.symm⟩
  agentSync := fun _ _ => False
  syncTypes := by simp
  hostSync := fun _ _ => False
  sources := fun b => if b then [false] else []
  chosen := fun b => if b then [0] else []

def before (a b : Bool) := a = false ∧ b = true

theorem only_step {p : Rel Bool} (single : ∀ a b, p a b → before a b)
    {a b} (h : Path p a b) : before a b := by
  induction h with
  | edge h => exact single _ _ h
  | trans _ _ ha hb => exact ⟨ha.1,hb.2⟩

theorem hb_step {a b} (h : execution.hb a b) : before a b := by
  apply only_step _ h
  intro i j e
  cases i <;> cases j <;>
    simp [Execution.edge,Execution.agentOrder,Execution.synchronizes,Execution.overlapping,
      execution,initEvent,readEvent,Event.sc,Event.init,Event.region,Region.overlap,before] at *

theorem valid : execution.Valid where
  sourcesOk := by
    intro a r reads range
    cases a
    · contradiction
    change some location = some r at range
    cases range
    refine ⟨rfl,by decide,?_⟩
    intro i b hb
    change [false][i]? = some b at hb
    cases i <;> simp at hb
    subst b
    exact ⟨trivial,location,rfl,by unfold Region.contains; decide⟩
  hostOk := by
    refine ⟨⟨by simp [execution],by simp [execution]⟩,by simp [execution],?_⟩
    intro a path
    have s := only_step (fun i j e => by
      cases i <;> cases j <;> simp [Execution.agentOrder,execution,before] at *) path
    simp [before] at s
  order := by
    refine ⟨fun a h => ?_,fun _ _ _ => Path.trans⟩
    have s := hb_step h
    simp [before] at s
  chosenOk := by
    intro a reads
    cases a
    · contradiction
    exact ⟨reads,location,rfl,.write (r := location) (order := .init) (tear := true)
      (bytes := [0]) rfl rfl .nil⟩
  coherence := by
    intro a r i w reads _ _
    cases a
    · contradiction
    exact ⟨fun h => Bool.noConfusion (hb_step h).1,by
      rintro ⟨v,_,_,_,_,h,k⟩
      exact Bool.noConfusion ((hb_step h).2.symm.trans (hb_step k).1)⟩
  tear := by
    intro a w v _ hw _ _ _ _ hv
    cases a <;> simp [Execution.readsFrom,execution] at hw hv
    exact hw.2.1.trans hv.2.1.symm
  sequential := by
    refine ⟨before,⟨⟨?_,?_⟩,?_⟩,fun _ _ => hb_step,?_,?_⟩
    · simp [before]
    · exact fun _ _ _ h k => ⟨h.1,k.2⟩
    · intro a b; cases a <;> cases b <;> simp [before]
    · rintro a w _ ⟨v,_,_,h,k,_⟩
      exact Bool.noConfusion (h.2.symm.trans k.1)
    · intro w _ sc; cases w <;> contradiction

def participating (δ : Dispatch) (a : Nat) := if a = 0 then some (byteRun δ) else none

theorem generated (δ : Dispatch) : ValidRuns execution (participating δ) where
  valid := valid
  growth := by
    apply Growth.noHooks _ valid
    intro a r eq
    cases a <;> simp [participating] at eq
    subst r
    rfl
  generated := by
    constructor
    · intro a i m e
      cases a
      · change events[i]? = some m at e
        match i with
        | 0 => cases e; exact ⟨false,rfl,rfl,rfl,fun h => False.elim h⟩
        | 1 => cases e; exact ⟨true,rfl,rfl,rfl,fun _ => rfl⟩
        | _+2 => simp [events] at e
      · simp [logsOf,participating] at e
    · intro e
      cases e
      · exact ⟨⟨initEvent,[]⟩,rfl,rfl,fun h => False.elim h⟩
      · exact ⟨⟨readEvent,[0]⟩,rfl,rfl,fun _ => rfl⟩
  uniqueCreator := by
    intro a b r s _ ha hb _ _
    cases a <;> cases b <;> simp_all [participating]
  capacities := by
    intro a b r s _ i j ha hb hi hj
    cases a <;> cases b <;> simp [participating] at ha hb
    subst r s
    exact Option.some.inj (hi.symm.trans hj)
  bounds := by
    intro e r he
    cases e <;> change some location = some r at he <;> cases he <;>
      exact ⟨byteRun δ,1,rfl,rfl,by decide⟩

end Checks.Atomics
