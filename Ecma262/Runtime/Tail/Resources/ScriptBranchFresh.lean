module

public import Ecma262.Runtime.EnvironmentRecords.Frame
public import Ecma262.Runtime.Tail.Resources.ScriptBranchCode

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.ScriptBranch
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

/-- A finite execution changes at most a bounded set of generator and
script addresses. Pausing a generator changes the recorded continuation,
so equality is asserted only outside the modified range. -/
def Records (a b : ObjectId → Option GeneratorFrame) (u v : Nat → Option ScriptRecord) : Prop :=
  ∃ k : Nat, ∀ j, k ≤ j → b ⟨j⟩ = a ⟨j⟩ ∧ v j = u j

theorem Records.refl (a u) : Records a a u u := ⟨0,fun _ _ => ⟨rfl,rfl⟩⟩

theorem Records.trans (one : Records a b u v) (two : Records b c v w) : Records a c u w := by
  obtain ⟨k,f⟩ := one
  obtain ⟨l,g⟩ := two
  refine ⟨max k l,fun j high => ?_⟩
  obtain ⟨left,right⟩ := f j (by omega)
  obtain ⟨left',right'⟩ := g j (by omega)
  exact ⟨left'.trans left,right'.trans right⟩

theorem Records.generator (a u) (i : ObjectId) (v : Option GeneratorFrame) :
    Records a (fun j => if j = i then v else a j) u u := by
  refine ⟨i.id+1,fun j high => ⟨ite_eq_right ?_,rfl⟩⟩
  intro e
  have same : j = i.id := congrArg ObjectId.id e
  omega

theorem Records.script (a u) (i : Nat) (v : ScriptRecord) :
    Records a a u (fun j => if j = i then some v else u j) :=
  ⟨i+1,fun j high => ⟨rfl,ite_eq_right (by omega)⟩⟩

theorem records {p : Program α} (work : Runs δ h p f out) :
    Records h.generators f.generators h.scripts f.scripts := by
  induction work using Runs.rec
    (motive_2 := fun {_ _} a _ _ b _ _ => Records a.generators b.generators a.scripts b.scripts)
    (motive_3 := fun {_} a _ b _ _ _ => Records a.generators b.generators a.scripts b.scripts)
    (motive_4 := fun a _ _ _ b _ => Records a.generators b.generators a.scripts b.scripts)
    (motive_5 := fun {_} a _ b _ _ => Records a.generators b.generators a.scripts b.scripts)
  all_goals try first
    | exact .refl _ _
    | assumption
    | exact .generator _ _ _ _
    | exact .script _ _ _ _
    | apply Records.trans <;> assumption
  case saveGenerator ih => exact (Records.generator _ _ _ _).trans ih
  case saveGenerator => intro ih; exact (Records.generator _ _ _ _).trans ih
  case generatorFinish ih => exact (Records.generator _ _ _ _).trans ih
  case generatorPause point _ _ _ _ _ _ _ _ ih =>
    cases point <;> exact ((Records.generator _ _ _ _).trans ih).trans (.generator _ _ _ _)
  case growBuffer allowed ih => cases allowed <;> exact ih

theorem space_after {p : Program α} {h f : Heap} (work : Runs δ h p f out)
    (initEnv : ∀ j, h.envs j = none) (initGen : ∀ j, h.generators j = none)
    (initScript : ∀ j, h.scripts j = none)
    (objects : ∀ j : ObjectId, start ≤ j.id → f.objects j = none) :
    ∃ k, Lexical.Room f k ∧ f.scripts k = none := by
  obtain ⟨a,env⟩ := EnvironmentRecords.frame work
  obtain ⟨b,other⟩ := records work
  let k := max start (max a b)
  refine ⟨k,?_,(other k (by unfold k;omega)).2.trans (initScript k)⟩
  intro j hi
  have aux : a ≤ (⟨j⟩ : EnvId).id := by change a ≤ j; unfold k at hi; omega
  exact ⟨(env _ aux).trans (initEnv _),objects _ (by change start ≤ j;unfold k at hi;omega),
    (other j (by unfold k at hi;omega)).1.trans (initGen _)⟩

end Ecma262.Runtime.Tail.Resources.ScriptBranch
