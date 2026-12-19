import Ecma262.Runtime.Runner.Deferred.Outcomes

namespace Checks.ImportLedger
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ImportLedger
open Ecma262.Runtime.Runner Ecma262.Runtime.Runner.Deferred
set_option maxHeartbeats 1000000

/-- Equal specifiers and referrers. The second request differs only in
its graph state. Both queue lengths and the number of replies would
still match after swapping the two graph payloads. -/
def second (g : LoadRequest) : LoadRequest := {g with state := g.state + 1}

def issue (g : LoadRequest) (d : DynamicLoadRequest) : Program Unit := do
  Program.issue (.requestModule g)
  Program.issue (.requestDynamic d)
  Program.issue (.requestModule (second g))
  Program.issue (.requestDynamic d)

def take : Program Unit := do
  let _ ← Program.issue (.takeRequest 0)
  let _ ← Program.issue (.takeDynamicRequest 0)
  let _ ← Program.issue (.takeDynamicRequest 0)
  let _ ← Program.issue (.takeRequest 0)

def issued (g : LoadRequest) (d : DynamicLoadRequest) :=
  (((Runner.empty.enqueueGraph g).enqueueDynamic d).enqueueGraph (second g)).enqueueDynamic d

def drained (g : LoadRequest) (d : DynamicLoadRequest) :=
  {issued g d with loadRequests := [],dynamicRequests := []}

theorem actual (δ : Dispatch) (g : LoadRequest) (d : DynamicLoadRequest) :
    Runs δ Runner.empty (issue g d) (issued g d) (.ok ()) ∧
    Runs δ (issued g d) take (drained g d) (.ok ()) := by
  constructor
  · exact .step .requestModule (.step .requestDynamic (.step .requestModule
      (.step .requestDynamic .done)))
  · exact .step (.takeRequest rfl) (.step (.takeDynamicRequest rfl)
      (.step (.takeDynamicRequest rfl) (.step (.takeRequest rfl) .done)))

theorem exact_order (g : LoadRequest) (d : DynamicLoadRequest)
    (gs : List LoadRequest) (ds : List DynamicLoadRequest) :
    Accounts gs ds (drained g d) ∧ Balanced (drained g d) (gs.length + ds.length) ↔
      gs = [g,second g] ∧ ds = [d,d] := by
  constructor
  · rintro ⟨accounted,total⟩
    change 4 = 0 + (gs.length + ds.length) at total
    have eq : 4 = gs.length + ds.length := by omega
    obtain ⟨a,b,_⟩ := accounted.complete (Nat.le_of_eq eq)
    exact ⟨a.symm,b.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨List.Sublist.refl _,List.Sublist.refl _⟩,rfl⟩

theorem swapped (g : LoadRequest) (d : DynamicLoadRequest) :
    Balanced (drained g d) 4 ∧ ¬Accounts [second g,g] [d,d] (drained g d) := by
  refine ⟨rfl,fun wrong => ?_⟩
  have eq := ((exact_order g d _ _).mp ⟨wrong,rfl⟩).1
  have bad := congrArg LoadRequest.state (List.cons.inj eq).1
  simp [second] at bad

theorem lost_duplicate (g : LoadRequest) (d : DynamicLoadRequest) :
    Accounts [g,second g] [d] (drained g d) ∧ ¬Balanced (drained g d) 3 :=
  ⟨⟨List.Sublist.refl _,.cons _ (List.Sublist.refl _)⟩,by change 4 ≠ 3; decide⟩

end Checks.ImportLedger
