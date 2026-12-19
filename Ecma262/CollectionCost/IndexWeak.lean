module

public import Ecma262.CollectionCost.Reclamation
public import Ecma262.CollectionKeys.Weak

@[expose] public section

namespace Ecma262.CollectionCost.Index
open Collections CollectionKeys Ecma262.Runtime Ecma262.Runtime.WeakProcessing Std

variable {α : Type} {t : Index α} {xs : Entries α} {h : Heap} {k : Value}

theorem Agrees.weak (ok : t.Agrees xs) (valid : Weak h xs)
    (allowed : Identity.language h k = true) (v : α) :
    (t.access k).2.map Prod.snd = some v ↔
      ∃ u, some (u,v) ∈ xs ∧ Value.sameValue u k = true := by
  rw [ok.value,valid.sameValue allowed]

theorem Agrees.weak_miss (ok : t.Agrees xs) (valid : Weak h xs)
    (bad : Identity.language h k = false) : (t.access k).2 = none := by
  have miss := ok.value k
  rw [valid.unavailable bad] at miss
  exact Option.map_eq_none_iff.mp miss

theorem Agrees.weak_sweep (ok : t.Agrees xs) (valid : Weak h xs) (removed : Targets)
    (q : Value) :
    ((t.reclaim removed).access q).2.map Prod.snd =
      if q ∈ removed then none else (t.access q).2.map Prod.snd := by
  rw [(ok.reclaim removed).value,valid.lookup_sweep,ok.value]

theorem Agrees.weak_append (ok : t.Agrees xs) (allowed : Identity.language h k = true)
    (miss : (t.access k).2 = none) (v : α) :
    (t.put k v).2.Agrees (xs ++ [some (k,v)]) := by
  have empty : lookup k xs = none := by rw [← ok.value,miss]; rfl
  have appended := ok.put k v
  rw [put_miss empty,eligible_canon allowed] at appended
  exact appended

end Ecma262.CollectionCost.Index
