import Ecma262.CollectionCost.Sweep
import Ecma262.CollectionCost.Ordered
import Ecma262.CollectionCost.StorageOps

namespace Checks.CollectionStorage
open Ecma262 CollectionCost Collections

theorem represents (xs : Entries α) :
    Storage.load xs = Storage.store (Ordered.ofEntries xs) :=
  Storage.ext (Ordered.view_ofEntries xs).symm

theorem after_clear (s : Storage Value) (k v : Value) :
    (s.clear.put k v).next (.active 0) = (some (canon k,v),.active (s.view.length + 1)) := by
  induction s using Quot.inductionOn with
  | _ r =>
    change (r.tree.clear.put k v).next (.active 0) = (some (canon k,v),.active (r.view.length + 1))
    rw [Ordered.next,Ordered.clear_insert _ _ _ _ (Nat.zero_le _),r.tree.indexed.length,r.exact]

theorem reclaimed_positions (s : Storage Value) (keys : List Value) (i : Nat) :
    (s.reclaim keys).view[i]? =
      s.view[i]?.map (fun entry => entry.filter (fun (k,_) => !keys.contains k)) := by
  rw [Storage.reclaim_eq,Storage.view_load,Runtime.WeakProcessing.clearEntries,List.getElem?_map]

end Checks.CollectionStorage
