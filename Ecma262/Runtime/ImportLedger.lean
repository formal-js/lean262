module

public import Ecma262.Runtime.Core

@[expose] public section

namespace Ecma262.Runtime.ImportLedger

/-- A ledger can name specific requests already taken off the heads of
the queues. Some other commands can also take entries at arbitrary
indices. For now the ledger may account for only some of those takes. -/
def Accounts (gs : List LoadRequest) (ds : List DynamicLoadRequest) (h : Heap) : Prop :=
  (gs ++ h.loadRequests).Sublist h.issuedGraph.reverse ∧
  (ds ++ h.dynamicRequests).Sublist h.issuedDynamic.reverse

def Between (h f : Heap) : Prop := ∀ gs ds, Accounts gs ds h → Accounts gs ds f

theorem Between.trans (a : Between h mid) (b : Between mid f) : Between h f :=
  fun gs ds p => b gs ds (a gs ds p)

theorem appendGraph (h : Heap) (g : LoadRequest) : Between h (h.enqueueGraph g) := by
  intro gs ds prev
  refine ⟨?_,prev.2⟩
  simpa only [Heap.enqueueGraph,List.reverse_cons,List.append_assoc] using
    prev.1.append_right [g]

theorem appendDynamic (h : Heap) (d : DynamicLoadRequest) : Between h (h.enqueueDynamic d) := by
  intro gs ds prev
  refine ⟨prev.1,?_⟩
  simpa only [Heap.enqueueDynamic,List.reverse_cons,List.append_assoc] using
    prev.2.append_right [d]

theorem dropGraph (h : Heap) (i : Nat) :
    Between h {h with loadRequests := h.loadRequests.eraseIdx i} :=
  fun gs _ prev =>
    ⟨((List.eraseIdx_sublist _ i).append_left gs).trans prev.1,prev.2⟩

theorem dropDynamic (h : Heap) (i : Nat) :
    Between h {h with dynamicRequests := h.dynamicRequests.eraseIdx i} :=
  fun _ ds prev =>
    ⟨prev.1,((List.eraseIdx_sublist _ i).append_left ds).trans prev.2⟩

theorem unchanged (a b : Heap) (g : a.loadRequests = b.loadRequests)
    (d : a.dynamicRequests = b.dynamicRequests) (ig : a.issuedGraph = b.issuedGraph)
    (idyn : a.issuedDynamic = b.issuedDynamic) : Between a b := by
  intro gs ds p
  exact ⟨by rw [← g,← ig]; exact p.1,by rw [← d,← idyn]; exact p.2⟩

set_option maxHeartbeats 3000000 in
theorem runtime {p : Program α} (run : Runs δ h p f out) : Between h f := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => Between a b)
    (motive_3 := fun {_} a _ b _ _ _ => Between a b)
    (motive_4 := fun a _ _ _ b _ => Between a b)
    (motive_5 := fun {_} a _ b _ _ => Between a b)
  all_goals try first
    | exact fun _ _ => id
    | assumption
    | apply Between.trans <;> assumption
    | exact appendGraph _ _
    | exact appendDynamic _ _
    | exact dropGraph _ _
    | exact dropDynamic _ _
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case saveGenerator => exact id
  case growBuffer allowed ih => cases allowed <;> exact ih

theorem Accounts.complete (p : Accounts gs ds f)
    (total : f.issuedGraph.length + f.issuedDynamic.length ≤ gs.length + ds.length) :
    f.issuedGraph.reverse = gs ∧ f.issuedDynamic.reverse = ds ∧
    f.loadRequests = [] ∧ f.dynamicRequests = [] := by
  have a := p.1.length_le
  have b := p.2.length_le
  simp only [List.length_append,List.length_reverse] at a b
  have g := List.length_eq_zero_iff.mp (show f.loadRequests.length = 0 by omega)
  have d := List.length_eq_zero_iff.mp (show f.dynamicRequests.length = 0 by omega)
  have one := p.1.eq_of_length_le (by simp only [List.length_append,List.length_reverse]; omega)
  have two := p.2.eq_of_length_le (by simp only [List.length_append,List.length_reverse]; omega)
  rw [g,List.append_nil] at one
  rw [d,List.append_nil] at two
  exact ⟨one.symm,two.symm,g,d⟩

end Ecma262.Runtime.ImportLedger
