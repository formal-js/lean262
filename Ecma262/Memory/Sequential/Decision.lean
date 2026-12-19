module

public import Ecma262.Memory.Sequential.Order

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Memory.Sequential
open Execution

variable {n : Nat} {x : Execution (Fin n)} {a w : Fin n}

private theorem bytes_of_entries {i : Nat} {ws : List (Fin n)} {bs : Bytes}
    (len : bs.length = ws.length)
    (each : ∀ j v b, ws[j]? = some v → bs[j]? = some b → Byte x a (i+j) v b) :
    BytesOk x a i ws bs := by
  induction ws generalizing i bs with
  | nil => cases bs <;> first | trivial | contradiction
  | cons v vs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [BytesOk]
      refine ⟨each 0 v b rfl rfl,ih (Nat.succ.inj len) ?_⟩
      intro j w c src val
      rw [Nat.add_right_comm, Nat.add_assoc]
      exact each (j+1) w c src val

theorem Local.earlier (one : Local x) (valid : x.Valid) (hb : x.hb a w) : a < w := by
  apply Classical.byContradiction
  intro neg
  have ge : w.val ≤ a.val := Nat.le_of_not_lt neg
  rcases Nat.eq_or_lt_of_le (show w.val ≤ a.val from ge) with eq|lt
  · cases Fin.ext eq
    exact valid.order.1 _ hb
  · exact valid.order.1 _ (.trans hb (.edge (.inl (one.before lt))))

theorem Local.checked (one : Local x) (v : x.Valid) : Check x := by
  refine ⟨fun a init b cross =>
      one.earlier v (.edge (.inr (.inr ⟨init,crossing_iff.mp cross⟩))),?_⟩
  intro a reads
  obtain ⟨r,reg⟩ := read_region reads
  obtain ⟨len,noSelf,src⟩ := v.sourcesOk a r reads reg
  unfold Read
  rw [start,reg,Option.getD_some]
  refine ⟨len,bytes_of_entries ((x.chosen_size v a r reads reg).trans len.symm) ?_,?_⟩
  · intro j w b hit val
    obtain ⟨write,s,dest,cov⟩ := src j w hit
    obtain ⟨after,latest⟩ := v.coherence a r j w reads reg hit
    have lt : w < a := by
      have ne : w.val ≠ a.val := by
        intro eq
        cases Fin.ext eq
        exact noSelf (List.mem_of_getElem? hit)
      rcases Nat.lt_or_gt_of_ne ne with h|h
      · exact h
      · exact False.elim (after (.edge (.inl (one.before h))))
    refine ⟨lt,write,covers_iff.mpr ⟨s,dest,cov⟩,
      (chosen_byte v.chosenOk reads reg hit).symm.trans val,?_⟩
    intro f wf fa wrote covered
    obtain ⟨t,range,contains⟩ := covers_iff.mp covered
    exact latest ⟨f,t,wrote,range,contains,.edge (.inl (one.before wf)),.edge (.inl (one.before fa))⟩
  · rintro nt w mem ⟨wn,wr⟩ b other ⟨bn,br⟩
    have fromMem {k} (hk : k ∈ x.sources a) (region : (x.event k).region = (x.event a).region) :
        x.readsFrom a k := ⟨reads,hk,by simp [shared,region,reg]⟩
    exact v.tear _ _ _ nt (fromMem mem wr) wn ⟨r,reg,wr.trans reg⟩
      ⟨r,br.trans reg,wr.trans reg⟩ bn (fromMem other br)

/-- The local test is complete as well as sound for a supplied
finite single-agent candidate. Source selection is a separate search. -/
theorem check_iff (one : Local x) : Check x ↔ x.Valid :=
  ⟨fun ok => ok.valid one,one.checked⟩

end Ecma262.Memory.Sequential
