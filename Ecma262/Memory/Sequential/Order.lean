module

public import Ecma262.Memory.Sequential.Values

@[expose] public section

namespace Ecma262.Memory.Sequential
open Execution

variable {n : Nat} {x : Execution (Fin n)} {a b w : Fin n}

theorem Local.before (one : Local x) (lt : a < b) : x.agentOrder a b :=
  ⟨one.agent a b,by rw [one.index,one.index]; exact lt⟩

theorem Local.lt (one : Local x) (ao : x.agentOrder a b) : a < b := by
  have h := ao.2
  rw [one.index,one.index] at h
  exact h

theorem Local.validHost (one : Local x) : x.validHost := by
  refine ⟨⟨fun e => one.hostSync e e,fun a b _ bad => False.elim (one.hostSync a b bad)⟩,
    fun a b bad => False.elim (one.hostSync a b bad),?_⟩
  have forward {a b} (p : Path (fun i j => x.hostSync i j ∨ x.agentOrder i j) a b) :
      a < b := by
    induction p with
    | edge h => exact one.lt (h.resolve_left (one.hostSync _ _))
    | trans _ _ ab bc => exact Nat.lt_trans ab bc
  exact fun e h => Nat.lt_irrefl e.val (forward h)

theorem Check.forward (ok : Check x) (one : Local x) (hb : x.hb a b) : a < b := by
  induction hb with
  | edge e =>
    rcases e with ao|(⟨src,_⟩|sync|host)|⟨init,cross⟩
    · exact one.lt ao
    · exact ok.earlier src.1 src.2.1
    · exact False.elim (one.agentSync _ _ sync)
    · exact False.elim (one.hostSync _ _ host)
    · exact ok.1 _ init _ (crossing_iff.mpr cross)
  | trans _ _ ab bc => exact Nat.lt_trans ab bc

theorem Check.coherent (ok : Check x) (one : Local x) : x.coherent := by
  intro a r i w reads range hit
  obtain ⟨_,lt,_,_,_,latest⟩ := ((ok.2 a reads).regular range).2.at_index hit
  refine ⟨fun hb => Nat.lt_asymm lt (ok.forward one hb),?_⟩
  rintro ⟨v,s,write,reg,cov,wv,va⟩
  exact latest v (ok.forward one wv) (ok.forward one va) write (covers_iff.mpr ⟨s,reg,cov⟩)

/-- On one finite agent log, coherence already excludes all three
kinds of intervening write in the memory-order condition. -/
theorem Check.ordered (ok : Check x) (one : Local x) : x.memoryOrder (· < ·) := by
  refine ⟨⟨⟨fun i => Nat.lt_irrefl i.val,fun _ _ _ => Nat.lt_trans⟩,?_⟩,
    fun _ _ => ok.forward one,?_,?_⟩
  · intro a b ne
    exact Nat.lt_or_gt_of_ne (fun h => ne (Fin.ext h))
  · intro a w src bad
    obtain ⟨v,write,_,wv,va,equal⟩ := bad
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp src.2.1
    obtain ⟨r,range⟩ := read_region src.1
    obtain ⟨size,_,entry⟩ := ok.sources _ _ src.1 range
    obtain ⟨_,s,dest,covered⟩ := entry i w hit
    have inside : r.contains (r.start+i) := by
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      unfold Region.contains
      omega
    have vRange : ∃ u, (x.event v).region = some u ∧ u.contains (r.start+i) := by
      rcases equal with ⟨_,u,vreg,areg⟩|⟨_,_,_,u,wreg,vreg⟩|⟨_,_,_,u,vreg,areg⟩
      · cases Option.some.inj (range.symm.trans areg); exact ⟨_,vreg,inside⟩
      · cases Option.some.inj (dest.symm.trans wreg); exact ⟨_,vreg,covered⟩
      · cases Option.some.inj (range.symm.trans areg); exact ⟨_,vreg,inside⟩
    obtain ⟨u,uv,hitByte⟩ := vRange
    exact (ok.coherent one _ _ _ _ src.1 range hit).2 ⟨v,u,write,uv,hitByte,
      .edge (.inl (one.before wv)),.edge (.inl (one.before va))⟩
  · intro w _ _
    exact ⟨List.finRange n,fun a _ _ _ => List.mem_finRange a⟩

theorem Check.valid (ok : Check x) (one : Local x) : x.Valid where
  sourcesOk := ok.sources
  hostOk := one.validHost
  order := ⟨fun i step => Nat.lt_irrefl i.val (ok.forward one step),fun _ _ _ => Path.trans⟩
  chosenOk := ok.values
  coherence := ok.coherent one
  tear := ok.tear
  sequential := ⟨_,ok.ordered one⟩

end Ecma262.Memory.Sequential
