module

public import Ecma262.ValueDomain.Trig
public import Ecma262.ValueDomain.Power.Constants
public import Ecma262.ValueDomain.Power.Functions
public import Ecma262.ValueDomain.Power.Intervals

@[expose] public section

namespace Ecma262.ValueDomain.Approximation
open Ecma262.Runtime
open Number (scale)
open Math (Request)
set_option exponentiation.threshold 2200

/-- The exact mathematical target of any request. Exceptional results
are handled by the algorithm before it delegates to the policy. -/
def Target (r : Request) (z : Real) : Prop :=
  match r with
  | .function op n =>
    if Trigonometry.supported op then Trigonometry.Target (.function op n) z
    else Functions.Target op n z
  | .multipleOfPi n d => Trigonometry.Target (.multipleOfPi n d) z
  | .atanQuadrant a b y x => Trigonometry.Target (.atanQuadrant a b y x) z
  | .hypot k => 0 ≤ z ∧ z*z*Real.ofInt ((scale*scale:Nat):Int) = Real.ofInt k
  | .power x y => Power.Ideal x y z

theorem Target.unique {r z w} (p : Target r z) (q : Target r w) : z = w := by
  cases r with
  | function op n =>
    simp only [Target] at p q
    split at p <;> simp_all only [ite_true] <;> exact p.unique q
  | multipleOfPi | atanQuadrant => exact Trigonometry.Target.unique p q
  | power => exact Power.Ideal.unique p q
  | hypot =>
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    exact (Real.sq_eq_sq_iff a c).mp (Real.cancel (Real.ofInt_nonzero
      (a := ↑(scale*scale:Nat)) (by decide +kernel)) (b.trans d.symm))

theorem trig {r z} (h : Trigonometry.Target r z) : Target r z := by
  cases h with
  | function input ideal =>
    cases ideal <;> exact Trigonometry.Target.function input (by constructor <;> assumption)
  | multiple => exact Trigonometry.Target.multiple _ _ (by assumption)
  | atan2 => exact Trigonometry.Target.atan2 _ _ _ _ (by assumption) (by assumption)

theorem unary {op n r} (h : Math.decideUnary op n = .external r) : ∃ z, Target r z := by
  by_cases g : Trigonometry.supported op
  · obtain ⟨z,t⟩ := Trigonometry.delegated g h
    exact ⟨z,trig t⟩
  have f : Functions.supported op := by cases op <;> first | rfl | contradiction
  obtain ⟨z,t⟩ := Functions.delegated f h
  rw [Functions.request f h]
  refine ⟨z,?_⟩
  rw [Target,ite_eq_right g]
  exact t

theorem finite_list (ns : List Number) (h : ∀ n ∈ ns, n.isFinite = true) :
    ∃ xs : List Power.Term, ns = xs.map Power.asNumber := by
  induction ns with
  | nil => exact ⟨[],rfl⟩
  | cons n ns ih =>
    obtain ⟨xs,rfl⟩ := ih (fun m hm => h m (.tail _ hm))
    have f := h n (.head _)
    cases n with
    | finite s m => exact ⟨(s,m)::xs,rfl⟩
    | nan | inf => contradiction

theorem hypot {ns r} (h : Math.decideHypot ns = .external r) :
    ∃ xs : List Power.Term, ns = xs.map Power.asNumber ∧ Target r (Power.hypot xs) := by
  have ok : ∀ n ∈ ns, n.isFinite = true := by
    intro n mem
    unfold Math.decideHypot at h
    split at h
    · contradiction
    next hi =>
      split at h
      · contradiction
      next nan =>
        cases n with
        | finite => rfl
        | nan => exact False.elim (nan (List.any_eq_true.mpr ⟨_,mem,rfl⟩))
        | inf => exact False.elim (hi (List.any_eq_true.mpr ⟨_,mem,rfl⟩))
  obtain ⟨xs,rfl⟩ := finite_list ns ok
  rw [Power.hypot_request] at h
  split at h
  · contradiction
  cases Math.Decision.external.inj h
  exact ⟨xs,rfl,Power.hypot_exact xs⟩

/-- The unary functions, atan2 and variadic hypot all have one exact
mathematical target for every actual call to MathPolicy.approximate. -/
theorem delegated {args : MathInput} {r} (h : args.decision = .external r) :
    ∃ z, Target r z := by
  cases args with
  | unary => exact unary h
  | atan2 =>
    obtain ⟨z,t⟩ := Trigonometry.atan2_delegated h
    exact ⟨z,trig t⟩
  | hypot =>
    obtain ⟨xs,_,t⟩ := hypot h
    exact ⟨_,t⟩

theorem power {x y a b : Number} (h : x.exponentiate y = .approximate a b) :
    x = a ∧ y = b ∧ ∃ z, Target (.power a b) z := by
  obtain ⟨p,rfl,rfl⟩ := (Power.request_ideal ..).mp h
  exact ⟨rfl,rfl,p⟩

/-- The exact branch is preserved verbatim. In the delegated branch we
identify the unique real target, the implementation result, and the
mandatory output interval where applicable. No extra numerical error
bound is imposed on the implementation. -/
theorem resolve (policy : MathPolicy) (args : MathInput) :
    args.decision = .exact (policy.resolve args) ∨
    ∃ (r : Request) (h : args.decision = .external r) (z : Real), Target r z ∧
      (∀ w, Target r w → w = z) ∧
      policy.resolve args = policy.approximate args r h ∧
      Angles.Within args (policy.resolve args) := by
  have decision : ∃ d, args.decision = d := ⟨_,rfl⟩
  obtain ⟨d,h⟩ := decision
  cases d with
  | exact n => left;rw [policy.resolve_exact args h];exact h
  | external r =>
    obtain ⟨z,t⟩ := delegated h
    exact .inr ⟨r,h,z,t,fun _ w => w.unique t,policy.resolve_external _ h,Angles.delegated _ _ h⟩

end Ecma262.ValueDomain.Approximation
