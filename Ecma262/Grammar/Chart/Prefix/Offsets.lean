module
public import Std.Data.TreeSet.Basic
import Std.Data.TreeSet


@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix.Offsets

/-- Enumerate only the actual candidate lengths. Intersections with the
query window discard replies that consumed beyond the prefix. -/
def sparse (before rest : Nat) (lengths : List Nat) : List Nat :=
  let indices := lengths.filterMap fun n =>
    if rest ≤ n ∧ n ≤ before + rest then some (before + rest - n) else none
  (Std.TreeSet.ofList indices).toList

theorem exact_order (before rest : Nat) (lengths : List Nat) :
    (List.range (before+1)).filter (fun i => lengths.contains (before + rest - i)) =
      sparse before rest lengths := by
  have sorted : (sparse before rest lengths).Pairwise (· < ·) :=
    Std.TreeSet.ordered_toList.imp Nat.compare_eq_lt.mp
  have asc := List.pairwise_lt_range (n := before+1) |>.filter
    (fun i => lengths.contains (before + rest - i))
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => by omega) asc sorted
  rw [List.perm_ext_iff_of_nodup (asc.imp Nat.ne_of_lt) (sorted.imp Nat.ne_of_lt)]
  intro i
  simp only [sparse,List.mem_filter,List.mem_range,List.contains_iff_mem,
    Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.mem_filterMap]
  constructor
  · rintro ⟨h,m⟩
    refine ⟨_,m,?_⟩
    split <;> simp <;> omega
  · rintro ⟨n,m,h⟩
    split at h
    · have eq := Option.some.inj h
      rw [show before + rest - i = n by omega]
      exact ⟨by omega,m⟩
    · contradiction

end Ecma262.Grammar.Chart.Prefix.Offsets
