module

public import Ecma262.Runtime.ImportSchedule.Handlers

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportSchedule
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- The callback-only projection of host activity. Idle ticks stutter.
The non-idle branch mentions neither a target state nor a frame condition.
In particular no tail-preservation premise occurs here. -/
def Transition (δ : Dispatch) (resolver : Resolver) (n : Nat) (h f : Heap) : Prop :=
  match choose (graphTurn n) h with
  | none => f = h
  | some p => ∃ req, Delivered δ resolver n h f p req

namespace Mixed.Exact

def program (caller : Realm) (p : Position) (reply : ModuleCompletion) : Program Unit :=
  match p with
  | .graph i => finishLoadingImportedModule caller i reply
  | .dynamic i => finishDynamicImport caller i reply

/-- The payload at this position determines both the prescribed result
and the continuation. The completion realm is immaterial to the three
handlers in this host, even though Delivered quantifies over that realm. -/
structure Handler (r : Realm) (n : Nat) (h f : Heap) (p : Position) (req : Request) : Prop where
  found : p.request h = some req
  action : ∀ caller, Determined (ecmaDispatch r) h (program caller p (answer resolve n req)) f (.ok ())

variable {r : Realm} {n : Nat} {h f g : Heap} {p : Position} {req req' : Request}

theorem Handler.output (fixed : Handler r n h f p req)
    (callback : Delivered (ecmaDispatch r) resolve n h g p req') : g = f := by
  obtain ⟨eq,work⟩ := callback
  cases Option.some.inj (eq.symm.trans fixed.found)
  cases p <;> obtain ⟨caller,run⟩ := work <;> exact ((fixed.action caller).unique run).1

theorem Handler.delivered (fixed : Handler r n h f p req) :
    Delivered (ecmaDispatch r) resolve n h f p req := by
  cases p <;> exact ⟨fixed.found,r,(fixed.action r).run⟩

/-- A loaded child introduces precisely one new request behind every
surviving graph entry. The other queue stays identical. -/
theorem child_handler (r : Realm) (a b : Node) (n : Nat)
    (queued : h.loadRequests[0]? = some first)
    (ref : h.modules entry = some (source r a dependency))
    (target : h.modules child = some (source r b missing))
    (active : h.loadingStates 0 = some waiting) :
    Handler r n h (appendChild r a h) (.graph 0) (.inl first) ∧
      Preserves h (appendChild r a h) (some (.graph 0)) :=
  ⟨⟨congrArg (Option.map Sum.inl) queued,
    fun caller => loadChild r a b caller h queued ref target active⟩,
    List.prefix_append (h.loadRequests.eraseIdx 0) [second],List.prefix_rfl⟩

theorem graph_rejection (r : Realm) (b : Node) (n : Nat)
    (queued : h.loadRequests[0]? = some second)
    (ref : h.modules child = some (source r b missing))
    (active : h.loadingStates 0 = some extended)
    (fn : h.objects graphCap.reject = some (closure r graphRecord true))
    (live : h.promiseRecords graphRecord = some (.once (some graphCap.promise)))
    (pending : h.objects graphCap.promise = some (promise r)) :
    Handler r n h (failGraph r b h) (.graph 0) (.inl second) ∧
      Preserves h (failGraph r b h) (some (.graph 0)) :=
  ⟨⟨congrArg (Option.map Sum.inl) queued,
    fun caller => failChild r b caller h queued ref active fn live pending⟩,
    List.prefix_rfl,List.prefix_rfl⟩

theorem dynamic_rejection (r : Realm) (n : Nat)
    (queued : h.dynamicRequests[0]? = some (dynamic r))
    (unseen : h.importHistory (.realm r.identity) = {})
    (fn : h.objects dynamicCap.reject = some (closure r dynamicRecord true))
    (live : h.promiseRecords dynamicRecord = some (.once (some dynamicCap.promise)))
    (pending : h.objects dynamicCap.promise = some (promise r)) :
    Handler r n h (failDynamic r h) (.dynamic 0) (.inr (dynamic r)) ∧
      Preserves h (failDynamic r h) (some (.dynamic 0)) :=
  ⟨⟨congrArg (Option.map Sum.inr) queued,
    fun caller => failExtra r caller h queued unseen fn live pending⟩,
    List.prefix_rfl,List.prefix_rfl⟩

private theorem eligible {t : Bool} (e : choose t h = some p) :
    p.present h ∧ (p = .graph 0 ∨ p = .dynamic 0) := by
  cases p with
  | graph => obtain ⟨rfl,len⟩ := choose_graph e; exact ⟨len,.inl rfl⟩
  | dynamic => obtain ⟨rfl,len⟩ := choose_dynamic e; exact ⟨len,.inr rfl⟩

variable (r : Realm) (a b : Node)

/-- Both queues' live heads are covered in every phase, including
the phases reached when a dynamic request is serviced first. -/
theorem handlers (s : Phase) (n : Nat) (p : Position) (live : p.present (heap r a b s))
    (head : p = .graph 0 ∨ p = .dynamic 0) :
    ∃ req f, Handler r n (heap r a b s) f p req ∧ Preserves (heap r a b s) f (some p) := by
  rcases head with rfl|rfl
  · cases s <;> try exact (Nat.not_lt_zero _ live).elim
    · exact ⟨_,_,child_handler r a b n rfl rfl rfl rfl⟩
    · exact ⟨_,_,graph_rejection r b n rfl rfl rfl rfl rfl rfl⟩
    · exact ⟨_,_,child_handler r a b n rfl rfl rfl rfl⟩
    · exact ⟨_,_,graph_rejection r b n rfl rfl rfl rfl rfl rfl⟩
  · cases s <;> try exact (Nat.not_lt_zero _ live).elim
    all_goals exact ⟨_,_,dynamic_rejection r n rfl rfl rfl rfl rfl⟩

/-- Local correspondence between the actual relation and the generated
tick. No use of the Machine's preservation field. -/
theorem transition (s : Phase) (n : Nat) :
    Transition (ecmaDispatch r) resolve n (heap r a b s) f ↔
    f = heap r a b ((host r a b).tick n s).val := by
  have supplied := ((host r a b).tick n s).property.2
  change ∀ pos, choose (graphTurn n) (heap r a b s) = some pos →
    ∃ request, Delivered (ecmaDispatch r) resolve n (heap r a b s)
      (heap r a b ((host r a b).tick n s).val) pos request at supplied
  unfold Transition
  cases e : choose (graphTurn n) (heap r a b s) with
  | none =>
    have idle : ((host r a b).tick n s).val = s := by
      obtain ⟨empty,dyn⟩ := choose_none.mp e
      cases s <;> try contradiction
      all_goals unfold Machine.tick; generalize graphTurn n = t; cases t <;> rfl
    rw [idle]
  | some p =>
    obtain ⟨q,run⟩ := supplied p e
    have picked := eligible e
    obtain ⟨_,_,exactRun,_⟩ := handlers r a b s n p picked.1 picked.2
    constructor
    · rintro ⟨_,actual⟩; exact (exactRun.output actual).trans (exactRun.output run).symm
    · rintro rfl; exact ⟨q,run⟩


theorem preserve (s : Phase) (n : Nat)
    (step : Transition (ecmaDispatch r) resolve n (heap r a b s) f) :
    Preserves (heap r a b s) f (choose (graphTurn n) (heap r a b s)) := by
  unfold Transition at step
  cases e : choose (graphTurn n) (heap r a b s) with
  | none =>
    rw [e] at step
    change f = heap r a b s at step
    subst f
    exact ⟨List.prefix_rfl,List.prefix_rfl⟩
  | some p =>
    rw [e] at step
    obtain ⟨_,run⟩ := step
    have chosen := eligible e
    obtain ⟨_,_,exactRun,frame⟩ := handlers r a b s n p chosen.1 chosen.2
    rw [exactRun.output run]
    exact frame

theorem generated {hs : Nat → Heap} (s : Phase) :
    hs 0 = heap r a b s ∧ (∀ n, Transition (ecmaDispatch r) resolve n (hs n) (hs (n+1))) ↔
      hs = (host r a b).trace s := by
  constructor
  · rintro ⟨first,later⟩
    funext n
    induction n with
    | zero => exact first
    | succ n ih =>
      have next := later n
      rw [ih] at next
      exact (transition r a b ((host r a b).state s n) n).mp next
  · rintro rfl
    exact ⟨rfl,fun n => (transition r a b ((host r a b).state s n) n).mpr rfl⟩

/-- Every host execution started by the real loader and import() hook
obeys the full contract. Only the public prioritization and prescribed
replies occur in the step hypothesis. Preservation follows from unique
command effects and is not an input from the Machine structure. -/
theorem contract_of_runs {hs : Nat → Heap} {mid : Heap} {x y : Outcome Unit}
    (graph : Runs (ecmaDispatch r) (allocated r a b)
      (innerModuleLoading r 0 entry graphModuleLoader) mid x)
    (dynamic : Runs (ecmaDispatch r) mid
      (DynamicImport.load r (.realm r.identity) asyncRequest dynamicCap) (hs 0) y)
    (later : ∀ n, Transition (ecmaDispatch r) resolve n (hs n) (hs (n+1))) :
    x = .ok () ∧ y = .ok () ∧ hs = trace r a b ∧
      Contract (ecmaDispatch r) hs (selected hs) := by
  obtain ⟨issueGraph,issueDynamic⟩ := issue r a b
  obtain ⟨rfl,g⟩ := issueGraph.unique graph
  obtain ⟨first,d⟩ := issueDynamic.unique dynamic
  have same := (generated r a b .issued).mp ⟨first,later⟩
  refine ⟨g,d,same,fair ?_ ?_⟩
  · intro n
    have step := later n
    rw [same] at step ⊢
    exact preserve r a b ((host r a b).state .issued n) n step
  · intro n p picked
    have step := later n
    unfold Transition at step
    unfold selected at picked
    rw [picked] at step
    obtain ⟨_,done⟩ := step
    exact done.callback

end Mixed.Exact
end Ecma262.Runtime.ImportSchedule
