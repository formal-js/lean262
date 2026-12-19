module

public import Ecma262.Runtime.Runner.Indexed

@[expose] public section

namespace Ecma262.Runtime.Runner

/-- Search for finite derivations. The natural number bounds the search
depth only. The returned witness is a derivation of the original unbounded
relation. Exhaustion, missing methods and missing witnesses are distinct
from both normal and abrupt completions. -/
def reference (δ : Dispatch) (frames : Frames δ) : Nat → Evaluate δ
  | 0, _, _, _, _ => .error "execution search exhausted"
  | _+1, _, s, h, .endWith result => .ok ⟨h,result,s,.done⟩
  | fuel+1, _, s, h, .step cmd next => do
    let a ← Segment.dispatch δ frames (reference δ frames fuel) fuel s h cmd
    let b ← reference δ frames fuel a.next a.heap (next a.result)
    return ⟨b.heap,b.result,b.next,.step a.proof b.proof⟩
  | fuel+1, _, s, h, .loop state body next => do
    let a ← iterations δ (reference δ frames fuel) body (fuel+1) s h state
    let b ← reference δ frames fuel a.next a.heap (next a.result)
    return ⟨b.heap,b.result,b.next,.loop a.proof b.proof⟩
  | fuel+1, _, s, h, .saveGenerator g ctx task next =>
    match free : h.generators g with
    | none => do
      let b ← reference δ frames fuel s (h.storeFrame g (some ⟨ctx,fun _ => task⟩)) (next (.ok ()))
      return ⟨b.heap,b.result,b.next,.saveGenerator free b.proof⟩
    | some _ => .error "generator continuation already present"
  | fuel+1, _, s, h, .startAsync ctx cap task next => do
    let a ← Segment.start δ frames (reference δ frames fuel) fuel s h ctx cap task
    let b ← reference δ frames fuel a.next a.heap (next (.ok ()))
    return ⟨b.heap,b.result,b.next,.startAsync a.proof b.proof⟩

/-- Use the proven table representation during proof search. See
`Indexed.Equivalence` for equality to `reference` at every fuel. -/
def evaluateWith (δ : Dispatch) (frames : Frames δ) (fuel : Nat) : Evaluate δ :=
  Indexed.plain (Indexed.search δ frames fuel)

def evaluate (δ : Dispatch) : Nat → Evaluate δ := evaluateWith δ (noFrames δ)

end Ecma262.Runtime.Runner
