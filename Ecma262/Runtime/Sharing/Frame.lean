module

public import Ecma262.Runtime.Core

@[expose] public section

namespace Ecma262.Runtime.Sharing
open Memory

/-- Ordinary execution never fabricates host events, reclaims a shared
block identity or changes the capacity originally reserved for it. -/
structure Advances (blocks more : Nat → Option Nat) (es fs : List MemoryEntry) : Prop where
  kept : ∀ i n, blocks i = some n → more i = some n
  suffix : ∃ added, fs = es ++ added ∧ ∀ m ∈ added, m.event ≠ .host

namespace Advances

theorem refl (b e) : Advances b b e e := ⟨fun _ _ h => h,[],by simp⟩

theorem trans (a : Advances b c xs ys) (d : Advances c f ys zs) :
    Advances b f xs zs := by
  obtain ⟨u,rfl,left⟩ := a.suffix
  obtain ⟨v,rfl,right⟩ := d.suffix
  exact ⟨fun i n h => d.kept i n (a.kept i n h),u ++ v,by simp,
    List.forall_mem_append.mpr ⟨left,right⟩⟩

theorem emit (b es) (m : MemoryEntry) (ok : m.event ≠ .host) :
    Advances b b es (es ++ [m]) :=
  ⟨fun _ _ h => h,[m],rfl,List.forall_mem_singleton.mpr ok⟩

theorem create (b : Nat → Option Nat) (es i n) (empty : b i = none) :
    Advances b (fun j => if j = i then some n else b j) es es := by
  refine ⟨?_,(refl b es).suffix⟩
  intro j size present
  have ne : j ≠ i := by rintro rfl; rw [empty] at present; contradiction
  rw [ite_eq_right ne,present]

abbrev Between (h k : Heap) :=
  Advances h.sharedBlocks k.sharedBlocks h.memoryEvents k.memoryEvents

set_option maxHeartbeats 2400000 in
theorem runtime {p : Program α} (run : Runs δ h p final out) : Between h final := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => Between a b)
    (motive_3 := fun {_} a _ b _ _ _ => Between a b)
    (motive_4 := fun a _ _ _ b _ => Between a b)
    (motive_5 := fun {_} a _ b _ _ => Between a b)
  all_goals unfold Between at *
  all_goals try first
    | exact refl _ _
    | assumption
    | exact create _ _ _ _ (by assumption)
    | exact emit _ _ _ (by intro eq; contradiction)
    | apply trans <;> assumption
  case saveGenerator => exact id
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case waiter emit _ _ _ => cases emit; exact refl _ _; exact Advances.emit _ _ _ (by simp)
  case growBuffer allowed ih => cases allowed <;> exact ih
  case compareExchange =>
    apply emit
    simp only
    split <;> simp

end Advances
end Ecma262.Runtime.Sharing
