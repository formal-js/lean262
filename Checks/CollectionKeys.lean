import Ecma262.CollectionKeys

namespace Checks.CollectionKeys
open Ecma262 Ecma262.Collections Ecma262.CollectionKeys Ecma262.Runtime

def neg := Value.number .negZero
def pos := Value.number .zero
def nan := Value.number .nan

def first : MapData := put neg .undefined []
def second := put nan (.boolean true) first
def third := put pos .null second
def fourth := put nan .undefined third

theorem normalized : Valid fourth :=
  (((Valid.nil.put_key neg Value.undefined).put_key nan (.boolean true)).put_key pos .null).put_key
    nan .undefined

theorem classes : keys fourth = [pos,nan] ∧
    lookup neg fourth = some .null ∧ lookup pos fourth = some .null ∧
    lookup nan fourth = some .undefined ∧ has fourth nan = true ∧
    mapGet fourth nan = mapGet fourth .null ∧ has fourth .null = false := by
  decide +kernel

theorem stable_positions :
    (delete neg fourth).2 = [none,some (nan,.undefined)] ∧
    put pos .null (delete neg fourth).2 = [none,some (nan,.undefined),some (pos,.null)] ∧
    keys (put pos .null (delete neg fourth).2) = [nan,pos] ∧
    size fourth = 2 ∧ size (delete neg fourth).2 = 1 := by
  decide +kernel

theorem callback_changed :
    ∃ resume, getOrInsertComputed [none] neg true = .ok (.invoke pos resume) ∧
      resume [none,some (nan,.null),some (pos,.undefined)] (.boolean true) =
        (.boolean true,[none,some (nan,.null),some (pos,.boolean true)]) := by
  exact ⟨fun xs v => (v,put neg v xs),rfl,rfl⟩

def sample : SetData := setAdd (setAdd (setAdd [none] neg) pos) nan

theorem positions :
    Valid sample ∧ setIndex sample neg = some 1 ∧ setIndex sample pos = some 1 ∧
    setIndex sample nan = some 2 ∧ setIndex (delete neg sample).2 pos = none ∧
    setIndex (setAdd (delete neg sample).2 neg) pos = some 3 := by
  have empty : Valid ([none] : SetData) := ⟨by simp,by simp⟩
  exact ⟨((empty.add neg).add pos).add nan,by decide +kernel⟩

theorem duplicate_yields :
    afterKey () .intersection [some (pos,())] sample (some neg) =
      .iterate () .intersection [some (pos,())] ∧
    afterKey () .symmetricDifference [] sample (some nan) =
      .iterate () .symmetricDifference [] ∧
    afterKey () .symmetricDifference [] [] (some neg) =
      .iterate () .symmetricDifference [some (pos,())] := by
  exact ⟨rfl,rfl,rfl⟩

theorem hidden_weak_entry {h : Heap} (o : ObjectId) (u : Value) :
    let data := [some (Value.object o,u)]
    Weak h data ∧
      Agree (fun k => k ≠ .object o) data (WeakProcessing.clearEntries [.object o] data) := by
  intro data
  have ok : Weak h data := Weak.insert (Weak.nil h) (k := .object o) rfl u
  exact ⟨ok,ok.hidden _ (by simp)⟩

theorem grouping :
    addToGroup (canon neg) .undefined
        (addToGroup (canon nan) .null (addToGroup (canon pos) (.boolean true) [])) =
      [(pos,[.boolean true,.undefined]),(nan,[.null])] := by
  decide +kernel

end Checks.CollectionKeys
