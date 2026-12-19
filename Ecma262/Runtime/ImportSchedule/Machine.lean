module

public import Ecma262.Runtime.ImportSchedule.Fair

@[expose] public section

namespace Ecma262.Runtime.ImportSchedule
open Grammar

/-- Only the public HostLoadImportedModule arguments and the delivery tick
are used to obtain an answer. Neither continuation payload appears here. -/
abbrev Resolver := Nat → ImportReferrer → ModuleRequest → Option Nat → ModuleCompletion

abbrev Request := LoadRequest ⊕ DynamicLoadRequest

def answer (resolve : Resolver) (n : Nat) : Request → ModuleCompletion
  | .inl g => resolve n (.module g.referrer) g.request g.hostDefined
  | .inr d => resolve n d.referrer d.request none

/-- The position and the original queued request must agree. In particular
one cannot deliver a graph result to a dynamic continuation or vice versa. -/
def Delivered (δ : Dispatch) (resolve : Resolver) (n : Nat) (h f : Heap)
    (p : Position) (request : Request) : Prop :=
  p.request h = some request ∧ match p with
  | .graph i => ∃ r, Runs δ h (finishLoadingImportedModule r i (answer resolve n request)) f (.ok ())
  | .dynamic i => ∃ r, Runs δ h (finishDynamicImport r i (answer resolve n request)) f (.ok ())

theorem Delivered.callback {δ : Dispatch} {resolve : Resolver} {n : Nat} {h f : Heap}
    {p : Position} {req : Request} (done : Delivered δ resolve n h f p req) :
    ImportSchedule.callback δ h f p := by
  cases p <;> obtain ⟨_,r,run⟩ := done <;> exact ⟨r,_,run⟩

/-- A local implementation may restrict its state type to reachable states.
For a nonempty queue the corresponding handler must supply a finite normal
execution of *one* finish operation and preserve the other pending requests.
The returned state may contain further requests. The idle handler may take
other host steps (e.g. the initial issuance of new requests). No fairness,
future trace or bound on the size of either queue is assumed. -/
structure Machine (δ : Dispatch) (State : Type) where
  heap : State → Heap
  resolve : Resolver
  graph : ∀ (n : Nat) (s : State) (g : LoadRequest), (heap s).loadRequests[0]? = some g →
    {t : State // Preserves (heap s) (heap t) (some (.graph 0)) ∧
      ∃ r, Runs δ (heap s)
        (finishLoadingImportedModule r 0 (answer resolve n (.inl g))) (heap t) (.ok ())}
  dynamic : ∀ (n : Nat) (s : State) (d : DynamicLoadRequest),
    (heap s).dynamicRequests[0]? = some d →
    {t : State // Preserves (heap s) (heap t) (some (.dynamic 0)) ∧
      ∃ r, Runs δ (heap s) (finishDynamicImport r 0 (answer resolve n (.inr d))) (heap t) (.ok ())}
  idle : ∀ (_ : Nat) (s : State), (heap s).loadRequests = [] →
    (heap s).dynamicRequests = [] → State := fun _ s _ _ => s

namespace Machine

variable {δ : Dispatch} {State : Type} (M : Machine δ State)

def tick (n : Nat) (s : State) :
    {t : State // let pick := choose (graphTurn n) (M.heap s)
                  Preserves (M.heap s) (M.heap t) pick ∧
                    ∀ p, pick = some p → ∃ req, Delivered δ M.resolve n (M.heap s) (M.heap t) p req} := by
  dsimp only
  match e : choose (graphTurn n) (M.heap s) with
  | none =>
    have empty := choose_none.mp e
    refine ⟨M.idle n s empty.1 empty.2,?_⟩
    refine ⟨⟨?_,?_⟩,by simp⟩ <;> simp [empty.1,empty.2]
  | some (.graph i) =>
    have ok := choose_graph e
    have found := List.getElem?_eq_getElem ok.2
    let job := M.graph n s _ found
    refine ⟨job.val,?_⟩
    simp only [ok.1]
    refine ⟨job.property.1,?_⟩
    intro p eq; cases eq
    exact ⟨_,congrArg (Option.map Sum.inl) found,job.property.2⟩
  | some (.dynamic i) =>
    have ok := choose_dynamic e
    have found := List.getElem?_eq_getElem ok.2
    let job := M.dynamic n s _ found
    refine ⟨job.val,?_⟩
    simp only [ok.1]
    refine ⟨job.property.1,?_⟩
    intro p eq; cases eq
    exact ⟨_,congrArg (Option.map Sum.inr) found,job.property.2⟩

def state (initial : State) : Nat → State
  | 0 => initial
  | n+1 => (M.tick n (state initial n)).val

def trace (initial : State) (n : Nat) : Heap := M.heap (M.state initial n)

variable (initial : State)

theorem frame (n : Nat) : Preserves (M.trace initial n) (M.trace initial (n+1))
    (selected (M.trace initial) n) := (M.tick n (M.state initial n)).property.1

theorem runs (n : Nat) (p : Position) (picked : selected (M.trace initial) n = some p) :
    ∃ req, Delivered δ M.resolve n (M.trace initial n) (M.trace initial (n+1)) p req :=
  (M.tick n (M.state initial n)).property.2 p picked

theorem contract : Contract δ (M.trace initial) (selected (M.trace initial)) :=
  fair (M.frame initial) fun n p chosen => by
    obtain ⟨_,done⟩ := M.runs initial n p chosen
    exact done.callback

/-- Delivery of an arbitrary outstanding request, with the result for the
original public arguments and a bound independent of all new imports. -/
theorem delivery (n : Nat) (p : Position) (req : Request)
    (found : p.request (M.trace initial n) = some req) :
    ∃ k q, k ≤ rank (graphTurn n) p ∧ Wait (M.trace initial) n p k ∧
      selected (M.trace initial) (n+k) = some q ∧
      Delivered δ M.resolve (n+k) (M.trace initial (n+k)) (M.trace initial (n+k+1)) q req := by
  have live : p.present (M.trace initial n) := by
    cases p <;> simp only [Position.request,Option.map_eq_some_iff] at found <;>
      obtain ⟨_,hit,_⟩ := found <;> exact (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨k,le,wait⟩ := bounded (M.frame initial) n p live
  obtain ⟨q,pick,same⟩ := wait.delivery
  obtain ⟨req',run⟩ := M.runs initial _ q pick
  have eq : req' = req := Option.some.inj (run.1.symm.trans (same.trans found))
  exact ⟨k,q,le,wait,pick,eq ▸ run⟩

end Machine
end Ecma262.Runtime.ImportSchedule
