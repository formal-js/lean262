module

public import Ecma262.Runtime.DataBlocks
public import Ecma262.Runtime.MemoryTrace

@[expose] public section

namespace Ecma262.Runtime.DataBlocks
open Memory

variable {src i dst j k : Nat} {ks : List Nat} {bs : Bytes} {x : Fin 256}

theorem pair_length (same : ks.length = bs.length) :
    (pairEvents src i dst j ks bs).length = 2 * ks.length := by
  induction ks generalizing bs with
  | nil => rfl
  | cons y ys ih =>
    cases bs with
    | nil => contradiction
    | cons z zs =>
      simp only [pairEvents,List.length_cons,ih (Nat.succ.inj same)]
      omega

theorem pair_at (offset : ks[k]? = some index) (choice : bs[k]? = some x) :
    (pairEvents src i dst j ks bs)[2*k]? = some (readEntry src (i+index) x) ∧
    (pairEvents src i dst j ks bs)[2*k+1]? = some (writeEntry dst (j+index) x) := by
  induction k generalizing ks bs with
  | zero =>
    cases ks <;> cases bs <;> simp_all [pairEvents]
  | succ k ih =>
    cases ks with
    | nil => contradiction
    | cons y ys =>
      cases bs with
      | nil => contradiction
      | cons z zs =>
        rw [Nat.mul_succ]
        exact ih offset choice

theorem logged {before after : List MemoryEntry} (valid : k < n)
    (choice : bs[k]? = some x) :
    let history := before ++ pairEvents src i dst j (List.range n) bs ++ after
    history[before.length + 2*k]? = some (readEntry src (i+k) x) ∧
    history[before.length + 2*k+1]? = some (writeEntry dst (j+k) x) := by
  have offset : (List.range n)[k]? = some k := by simp [valid]
  obtain ⟨r,w⟩ := pair_at (src := src) (i := i) (dst := dst) (j := j) offset choice
  intro history
  have one {idx : Nat} {e : MemoryEntry}
      (found : (pairEvents src i dst j (List.range n) bs)[idx]? = some e) :
      history[before.length+idx]? = some e := by
    have bound := List.getElem?_eq_some_iff.mp found
    unfold history
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left bound.choose]
    exact found
  exact ⟨one r,by rw [Nat.add_assoc]; exact one w⟩

/-- Each byte copied by an agent gives a read followed immediately by
a write, with the value justified by the source writes in that execution.
The original agent log may have arbitrary events before and after this copy. -/
theorem copy_events {E : Type} {execution : Execution E} {runs : Nat → Option AgentRun}
    (v : ValidRuns execution runs) {agent n : Nat} {before after : List MemoryEntry}
    (log : logsOf runs agent = before ++ pairEvents src i dst j (List.range n) bs ++ after)
    (size : bs.length = n) (choice : bs[k]? = some x) :
    ∃ read write, execution.agent read = agent ∧ execution.agentOrder read write ∧
      execution.index read = before.length + 2*k ∧ execution.index write = execution.index read + 1 ∧
      execution.event read = .read ⟨src,i+k,1⟩ false true ∧
      execution.chosen read = [x] ∧ execution.Compose (i+k) (execution.sources read) [x] ∧
      execution.event write = .write ⟨dst,j+k,1⟩ .unordered true [x] := by
  have bound : k < n := by rw [←size]; exact (List.getElem?_eq_some_iff.mp choice).choose
  have pair := logged (src := src) (dst := dst) (i := i) (j := j)
    (before := before) (after := after) bound choice
  dsimp only at pair
  rw [← log] at pair
  obtain ⟨read,a,b,p⟩ := v.generated.emitted _ _ _ pair.1
  obtain ⟨write,c,d,q⟩ := v.generated.emitted _ _ _ pair.2
  obtain ⟨e,ag,ix,ok⟩ := v.read_composed pair.1 True.intro rfl
  have same := execution.unique e read (ag.trans a.symm) (ix.trans b.symm)
  subst e
  exact ⟨read,write,a,⟨a.trans c.symm,by rw [b,d];omega⟩,b,by rw [b,d],p.1,
    p.2 True.intro,ok,q.1⟩

end Ecma262.Runtime.DataBlocks
