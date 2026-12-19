module

public import Ecma262.Runtime.Runner.Deferred.Repeatable

@[expose] public section

namespace Ecma262.Runtime.Runner.Deferred
open ImportLedger
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem drained (jobs : Drained δ owner r h queue final) : Between h final := by
  induction jobs with
  | done => exact fun _ _ => id
  | next step _ ih =>
    cases step with
    | run _ _ _ run => exact fun gs ds old => ih gs ds (runtime run gs ds old)

theorem timers (jobs : Waiters.Timers.Service δ r h final) : Between h final := by
  induction jobs with
  | done jobs _ => exact drained jobs.drained
  | timeout jobs fire _ ih =>
    cases fire with
    | run _ _ _ _ run =>
      exact fun gs ds old => ih gs ds (runtime run gs ds (drained jobs.drained gs ds old))

/-- Ordered replies, with the actual payload at every removal. Each
subsequence is in issue order. Graph continuation and dynamic import
are different operations even when their arguments have the same name. -/
inductive Answers (δ : Dispatch) (r : Realm) :
    List LoadRequest → List DynamicLoadRequest → List Response → Prop where
  | done : Answers δ r [] [] []
  | graph {g : LoadRequest} (matching : g.request = query a)
      (popped : Runs δ before (Program.issue (.takeRequest 0)) mid (.ok g))
      (resumed : Runs δ mid (graphResume r g res) after (.ok ()))
      (tail : Answers δ r gs ds events) :
      Answers δ r (g :: gs) ds (⟨.graph,a,res⟩ :: events)
  | dynamic {d : DynamicLoadRequest} (matching : d.request = query a)
      (popped : Runs δ before (Program.issue (.takeDynamicRequest 0)) mid (.ok d))
      (resumed : Runs δ mid (DynamicImport.finish r d res) after (.ok ()))
      (tail : Answers δ r gs ds events) :
      Answers δ r gs (d :: ds) (⟨.dynamic,a,res⟩ :: events)

theorem Answers.length (replies : Answers δ r gs ds events) :
    gs.length + ds.length = events.length := by
  induction replies <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem Answers.append (a : Answers δ r gs ds es) (b : Answers δ r gs' ds' es') :
    Answers δ r (gs ++ gs') (ds ++ ds') (es ++ es') := by
  induction a with
  | done => exact b
  | graph matchReq popped resumed _ ih => exact .graph matchReq popped resumed ih
  | dynamic matchReq popped resumed _ ih => exact .dynamic matchReq popped resumed ih

theorem Serviced.accounts (path : Serviced δ r files cache h f last events)
    (prior : Accounts gs ds h) :
    ∃ g d, Answers δ r g d events ∧ Accounts (gs ++ g) (ds ++ d) f := by
  induction path generalizing gs ds with
  | done _ jobs _ => exact ⟨[],[],.done,by simpa using timers jobs gs ds prior⟩
  | next _ jobs _ _ action _ _ ih =>
    have lead := timers jobs gs ds prior
    cases action with
    | @graph g rest before kind front matching kept popped resumed =>
      obtain ⟨ag,ad⟩ := kept.accounts gs ds lead
      rw [kept.graph,front] at ag
      have restAcc := runtime resumed (gs ++ [g]) ds
        ⟨by simpa only [List.append_assoc,List.singleton_append] using ag,ad⟩
      obtain ⟨_,_,tail,reached⟩ := ih restAcc
      rw [kind]
      exact ⟨_,_,.graph matching popped resumed tail,by simpa using reached⟩
    | @dynamic d rest before kind _ front matching kept popped resumed =>
      obtain ⟨ag,ad⟩ := kept.accounts gs ds lead
      rw [kept.dynamic,front] at ad
      have restAcc := runtime resumed gs (ds ++ [d])
        ⟨ag,by simpa only [List.append_assoc,List.singleton_append] using ad⟩
      obtain ⟨_,_,tail,reached⟩ := ih restAcc
      rw [kind]
      exact ⟨_,_,.dynamic matching popped resumed tail,by simpa using reached⟩

theorem Steps.serviced (path : Steps δ r files cache h f last n)
    (sourced : Sourced δ r files cache) (parsing : PreservesInputs δ r) :
    ∃ events, Serviced δ r files cache h f last events ∧ events.length = n := by
  induction path with
  | done jobs stop => exact ⟨[],.done sourced jobs stop,rfl⟩
  | next jobs queued loaded _ ih =>
    have step := resolve_iff.mp loaded
    obtain ⟨_,delivered,saved⟩ := step.delivery (head queued) parsing
    obtain ⟨_,tail,count⟩ := ih (step.sourced (picked queued) sourced)
    exact ⟨_,.next sourced jobs queued step delivered saved tail,by rw [List.length_cons,count]⟩

theorem atStart : Accounts [] [] Runner.empty := ⟨.slnil,.slnil⟩

/-- Every issue has a response, including repeated identical payloads.
The two equalities concern lists of records, not just their numbers. -/
structure Complete (δ : Dispatch) (r : Realm) (files : Directory) (f : Heap)
    (events : List Response) : Prop where
  answered : Answers δ r f.issuedGraph.reverse f.issuedDynamic.reverse events
  consistent : Consistent δ r files events
  repeated : Repeatable events
  clear : f.loadRequests = [] ∧ f.dynamicRequests = []

theorem close (answers : Answers δ r gs ds events)
    (prior : Accounts gs ds f) (bal : Balanced f events.length)
    (consistent : Consistent δ r files events) (repeatable : Repeatable events)
    (quiet : Series.synchronous {f with rejectionEvents := []} = true) : Complete δ r files f events := by
  obtain ⟨_,_,_,_,dyn,graph,_⟩ :=
    Series.synchronous_iff.mp quiet
  change f.loadRequests = [] at graph
  change f.dynamicRequests = [] at dyn
  unfold Balanced at bal
  simp only [graph,dyn,List.length_nil,Nat.zero_add,← answers.length] at bal
  obtain ⟨one,two,clear⟩ := prior.complete (Nat.le_of_eq bal)
  exact ⟨by rw [one,two]; exact answers,consistent,repeatable,clear⟩

end Ecma262.Runtime.Runner.Deferred
