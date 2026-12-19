import Ecma262.CollectionCost.Sweep
import Ecma262.CollectionCost.History

namespace Checks.CollectionStore
open Ecma262 CollectionCost Collections CollectionKeys.Direct Ecma262.Runtime
open CollectionCost.Counted
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def receiver : ObjectId := ⟨901⟩
def plus : Value := .number .zero
def minus : Value := .number .negZero
def nan : Value := .number .nan
def lone : Value := .string ⟨[0xdfff],by decide⟩

def commands : List (Request MapCall) :=
  [(.set,[minus,.bigint 8]),(.set,[nan,lone]),(.getOrInsert,[plus,.boolean false]),
   (.delete,[minus]),(.size,[]),(.set,[minus,.null]),(.has,[nan]),(.get,[nan])]

def emptyMap := Counted.ofEntries ([] : MapData)
def answer := process (applyMap receiver) emptyMap commands

theorem ordered :
    answer.1 = [.object receiver,.object receiver,.bigint 8,.boolean true,
      .number (Number.ofInt 1),.object receiver,.boolean true,lone] ∧
    answer.2.view = [none,some (nan,lone),some (plus,.null)] ∧ answer.2.live = 2 := by
  decide +kernel

theorem real (δ : Dispatch) (r : Realm) (h : Heap) (c : Cell)
    (found : h.objects receiver = some c) (empty : c.mapData = some []) :
    History δ (mapBody r receiver) h commands
      (mapFrame h receiver c answer.2) answer.1 :=
  (map_history (s := emptyMap) found empty commands _).mpr ⟨rfl,rfl⟩

def setOps : List (Request SetCall) :=
  [(.add,[lone]),(.add,[minus]),(.add,[plus]),(.clear,[]),(.add,[nan]),(.size,[])]
def members := process (applySet receiver) (Counted.ofEntries []) setOps

theorem clear_then_add :
    members.2.view = [none,none,some (nan,())] ∧ members.2.live = 1 ∧
    (Collections.next members.2.view (.active 1)).1 = some (nan,()) ∧
    (Collections.next members.2.view .finished).1 = none := by decide +kernel

def weak : Store Value := Store.ofEntries
  [some (.symbol ⟨1⟩,.bigint 5),none,some (.object ⟨1⟩,.bigint 6)]

theorem reclaim :
    (weak.sweep [.object ⟨1⟩]).view = [some (.symbol ⟨1⟩,.bigint 5),none,none] ∧
    (weak.sweep [.symbol ⟨1⟩]).get (.object ⟨1⟩) = .bigint 6 := by decide +kernel

end Checks.CollectionStore
