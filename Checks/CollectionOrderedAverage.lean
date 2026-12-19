import Ecma262.CollectionCost.OrderedAverage
import Ecma262.CollectionCost.Ordered

namespace Checks.CollectionOrderedAverage
open Ecma262 Ecma262.CollectionCost Ecma262.Collections Ecma262.ValueDomain

private def key := Value.number .negZero
private def live := Value.number .zero
private def other := Value.symbol ⟨1⟩

private def state := Ordered.ofEntries ([none,some (live,.undefined),none] : MapData)

private def samples : List (Ordered.Query Value 1) :=
  [⟨state,.read key,rfl⟩,⟨state,.put key .null,rfl⟩,⟨state,.reserve key .null,rfl⟩,
   ⟨state,.reserve other .null,rfl⟩,⟨state,.advance (.active 0),rfl⟩,
   ⟨state,.advance .finished,rfl⟩,⟨state,.remove key,rfl⟩]

theorem mixed : samples.map Ordered.ticks = [1,2,1,2,1,0,2] := by
  decide +kernel

theorem fractional : Ordered.mean samples * Real.ofInt 7 = Real.ofInt 9 := by
  have h := Ordered.mean_exact samples
  rw [mixed] at h
  exact h

theorem across_holes (n : Nat) :
    let s := Ordered.ofEntries (List.replicate n none : MapData)
    (s.clear.put key .null).comparisons (.advance (.active 0)) = 1 := by
  intro s
  change ((s.clear.put key .null).step (.active 0)).1 = 1
  exact congrArg Prod.fst (s.clear_insert key .null 0 (Nat.zero_le _))

end Checks.CollectionOrderedAverage
