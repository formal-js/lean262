module

public import Ecma262.Runtime.Runner.Core

@[expose] public section

namespace Ecma262.Runtime.Runner.Inspect

/-- A prefix of the actual computation, including context changes.
Unlike Segment.Result this carries no promise that the remaining stack
is fixed. It cannot be installed as a resumed async or generator frame. -/
inductive Result (δ : Dispatch) (h : Heap) (p : Program α) where
  | done (after : Heap) (s : Supply) (out : Outcome α) (proof : Runs δ h p after out)
  | pause (after : Heap) (s : Supply) (point : SuspensionPoint) (resume : Outcome Value → Program α)
      (proof : Suspends δ h p after point resume)

abbrev Reader (δ : Dispatch) :=
  {α : Type} → Supply → (h : Heap) → (p : Program α) → Except String (Result δ h p)

def afterLoop (go : Reader δ) (k : Outcome β → Program α) (s : Supply)
    (steps : Repeats δ h state body mid reply) :
    Except String (Result δ h (.loop state body k)) := do
  match ← go s mid (k reply) with
  | .done _ s out proof => return .done _ s out (.loop steps proof)
  | .pause _ s point resume proof => return .pause _ s point resume (.afterLoop steps proof)

def iteration (go : Reader δ) (s : Supply) (h : Heap)
    (state : σ) (body : σ → Program (σ ⊕ β)) (k : Outcome β → Program α) :
    Except String (Result δ h (.loop state body k)) := do
  match ← go s h (body state) with
  | .pause _ ns point _ proof => return .pause _ ns point _ (.inLoop proof)
  | .done mid ns out proof =>
    match out, proof with
    | .error _, abrupt => afterLoop go k ns (.abrupt abrupt)
    | .ok (.inr _), done => afterLoop go k ns (.stop done)
    | .ok (.inl another), more =>
      match ← go ns mid (.loop another body k) with
      | .done _ ns out finished => return .done _ ns out (Segment.moreLoop more finished)
      | .pause _ ns point resume paused => return .pause _ ns point resume (.nextIteration more paused)

/-- Internal commands still require an Executes witness. A suspension
inside a different method cannot be propagated as this frame's Await. -/
def read (δ : Dispatch) (frames : Frames δ) : Nat → Reader δ
  | 0, _, _, _, _ => .error "prefix search exhausted"
  | _+1, _, s, h, .endWith result => .ok (.done h s result .done)
  | _+1, _, s, h, .step (.suspendAt i) k => .ok (.pause h s (.awaitAt i) k .here)
  | _+1, _, s, h, .step (.yieldValue v) k => .ok (.pause h s (.yielding v) k .yielded)
  | n+1, _, s, h, .step cmd k => do
    let a ← Segment.dispatch δ frames (evaluateWith δ frames n) n s h cmd
    match ← read δ frames n a.next a.heap (k a.result) with
    | .done _ ns out proof => return .done _ ns out (.step a.proof proof)
    | .pause _ ns point resume proof => return .pause _ ns point resume (.step a.proof proof)
  | n+1, _, s, h, .loop state body k => iteration (read δ frames n) s h state body k
  | n+1, _, s, h, .saveGenerator g ctx body k =>
    match free : h.generators g with
    | some _ => .error "generator continuation already present"
    | none => do
      match ← read δ frames n s (h.storeFrame g (some ⟨ctx,fun _ => body⟩)) (k (.ok ())) with
      | .done _ ns out proof => return .done _ ns out (.saveGenerator free proof)
      | .pause _ ns point resume proof => return .pause _ ns point resume (.saveGenerator free proof)
  | n+1, _, s, h, .startAsync ctx cap task k => do
    let a ← Segment.start δ frames (evaluateWith δ frames n) n s h ctx cap task
    match ← read δ frames n a.next a.heap (k (.ok ())) with
    | .done _ ns out proof => return .done _ ns out (.startAsync a.proof proof)
    | .pause _ ns point resume proof => return .pause _ ns point resume (.nested a.proof proof)

end Ecma262.Runtime.Runner.Inspect
