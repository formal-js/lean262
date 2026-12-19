module

public import Ecma262.Runtime.Core

@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

/-- An execution can only change a bounded set of environment identities.
This is independent of how the caller's heap was constructed. -/
def Frame (a b : EnvId → Option Environment) : Prop :=
  ∃ n : Nat, ∀ i : EnvId, n ≤ i.id → b i = a i

theorem Frame.refl (a) : Frame a a := ⟨0,fun _ _ => rfl⟩

theorem Frame.trans (l : Frame a b) (r : Frame b c) : Frame a c := by
  obtain ⟨m,left⟩ := l
  obtain ⟨n,right⟩ := r
  exact ⟨max m n,fun i h => (right i (Nat.le_trans (Nat.le_max_right _ _) h)).trans
    (left i (Nat.le_trans (Nat.le_max_left _ _) h))⟩

theorem Frame.atId (a : EnvId → Option Environment) (id : EnvId) (x : Environment) :
    Frame a (fun j => if j = id then some x else a j) := by
  refine ⟨id.id+1,fun i h => ite_eq_right ?_⟩
  intro eq
  subst i
  omega

set_option maxHeartbeats 2000000 in
theorem frame {p : Program α} (run : Runs δ h p final out) : Frame h.envs final.envs := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => Frame a.envs b.envs)
    (motive_3 := fun {_} a _ b _ _ _ => Frame a.envs b.envs)
    (motive_4 := fun a _ _ _ b _ => Frame a.envs b.envs)
    (motive_5 := fun {_} a _ b _ _ => Frame a.envs b.envs)
  all_goals try first
    | exact .refl _
    | assumption
    | exact .atId _ _ _
    | apply Frame.trans <;> assumption
  case generatorPause point _ _ _ _ _ _ _ _ ih => cases point <;> exact ih
  case saveGenerator => exact id
  case growBuffer allowed ih => cases allowed <;> exact ih

end Ecma262.Runtime.EnvironmentRecords
