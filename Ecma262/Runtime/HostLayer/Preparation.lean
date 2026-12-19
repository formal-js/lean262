module

public import Ecma262.Runtime.HostLayer.Globals
public import Ecma262.Runtime.RealmStages.Global

@[expose] public section

namespace Ecma262.Runtime.HostLayer
open RealmStages EnvironmentRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
variable {δ : Dispatch} {h f : Heap} {r : Realm} {hooks : RealmHooks}
    {out : Outcome Unit} {k : ObjectId → Program Unit}

def afterChoice (r : Realm) (o : ObjectId) (h : Heap) : Heap :=
  store h r.globalEnv (.global (.create r.globalObject o))

/-- Steps 11–17. The first abrupt completion retains the heap effects of
the responsible host code and excludes every subsequent initialization step. -/
inductive Preparation (δ : Dispatch) (r : Realm) (hooks : RealmHooks) (h : Heap)
    (k : ObjectId → Program Unit) (f : Heap) : Outcome Unit → Prop where
  | globalFailed (made : Created δ r hooks h f (.error e)) :
      Preparation δ r hooks h k f (.error e)
  | thisFailed (made : Created δ r hooks h mid (.ok ()))
      (choice : Chosen δ r hooks mid f (.error e)) :
      Preparation δ r hooks h k f (.error e)
  | ready (made : Created δ r hooks h mid (.ok ())) (choice : Chosen δ r hooks mid chosen (.ok o))
      (fresh : chosen.envs r.globalEnv = none)
      (next : Runs δ (afterChoice r o chosen) (k o) f answer) :
      Preparation δ r hooks h k f answer

def finish (r : Realm) (hooks : RealmHooks) (k : ObjectId → Program Unit) : Program Unit :=
  Program.bind (hooks.makeGlobal r) fun _ =>
    Program.bind (hooks.makeThis r) fun o =>
      Program.bind (Program.issue (.newGlobalEnv r.globalEnv (.create r.globalObject o))) fun _ => k o

theorem finish_iff :
    Runs δ h (finish r hooks k) f out ↔ Preparation δ r hooks h k f out := by
  unfold finish
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,_,globalRun,rest⟩|⟨_,failed,rfl⟩)
    · rcases Conventions.question_iff.mp rest with ⟨_,_,choice,last⟩|⟨_,failed,rfl⟩
      · cases last with
        | step cmd tail =>
          obtain ⟨fresh,rfl,rfl⟩ := evidence cmd
          exact .ready (global_iff.mp globalRun) (this_iff.mp choice) fresh tail
      · exact .thisFailed (global_iff.mp globalRun) (this_iff.mp failed)
    · exact .globalFailed (global_iff.mp failed)
  · intro trace
    cases trace with
    | globalFailed made => exact .inr ⟨_,global_iff.mpr made,rfl⟩
    | thisFailed made choice =>
      exact .inl ⟨_,(),global_iff.mpr made,Conventions.question_iff.mpr
        (.inr ⟨_,this_iff.mpr choice,rfl⟩)⟩
    | ready made choice fresh next =>
      exact .inl ⟨_,(),global_iff.mpr made,Conventions.question_iff.mpr
        (.inl ⟨_,_,this_iff.mpr choice,.step (.newGlobalEnv fresh) next⟩)⟩

theorem prepare_iff :
    Runs δ h (hooks.prepare r k) f out ↔ h.realms r.identity = none ∧
      r.agentSignifier = δ.host.agentSignifier ∧ Preparation δ r hooks (entered r h) k f out := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨fresh,owner,rfl,rfl⟩ := startup cmd
      cases rest with
      | step ctx last =>
        obtain ⟨rfl,rfl⟩ := evidence ctx
        cases last with
        | step push tail =>
          obtain ⟨rfl,rfl⟩ := startup push
          exact ⟨fresh,owner,finish_iff.mp tail⟩
  · rintro ⟨fresh,owner,trace⟩
    exact .step (.registerRealm fresh owner) (.step .contexts
      (.step .replaceContexts (finish_iff.mpr trace)))


theorem prepared_iff {u : Unit} :
    Runs δ h (hooks.prepare r k) f (.ok u) ↔ h.realms r.identity = none ∧
      r.agentSignifier = δ.host.agentSignifier ∧
      ∃ mid chosen o,
        Created δ r hooks (entered r h) mid (.ok ()) ∧
        Chosen δ r hooks mid chosen (.ok o) ∧
        chosen.envs r.globalEnv = none ∧ Runs δ (afterChoice r o chosen) (k o) f (.ok u) := by
  rw [prepare_iff]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · intro trace
    cases trace with
    | ready made choice fresh next => exact ⟨_,_,_,made,choice,fresh,next⟩
  · rintro ⟨_,_,_,made,choice,fresh,next⟩
    exact .ready made choice fresh next

theorem ready_state (made : Created δ r hooks h mid (.ok ()))
    (choice : Chosen δ r hooks mid chosen (.ok o)) :
    LiveGlobal r mid ∧ Live (afterChoice r o chosen) o ∧
    (afterChoice r o chosen).envs r.globalEnv = some (.global (.create r.globalObject o)) ∧
    (∀ e, e ≠ r.globalEnv → (afterChoice r o chosen).envs e = chosen.envs e) := by
  have ok := (global_valid (global_iff.mpr made)).2 rfl
  exact ⟨ok,(this_valid ok (this_iff.mpr choice)).2 _ rfl,at_store,fun _ ne => elsewhere ne⟩

theorem initial_state (r : Realm) (h : Heap) :
    (entered r h).realms r.identity = some r ∧
    (entered r h).contexts = {realm := r} :: h.contexts ∧
    (∀ site, (entered r h).templates r.identity site = none) ∧
    (entered r h).importHistory (.realm r.identity) = {} ∧
    (entered r h).randomCounts r.identity = 0 := by
  simp [entered]

theorem abrupt_kind {e : Abrupt} :
    Host.normalOrThrow (α := α) (.error e) = Host.normalOrThrow (α := β) (.error e) := by
  cases e <;> rfl

theorem prepare_valid (run : Runs δ h (hooks.prepare r k) f out)
    (cont : ∀ mid chosen o, Created δ r hooks (entered r h) mid (.ok ()) →
      Chosen δ r hooks mid chosen (.ok o) → chosen.envs r.globalEnv = none →
      Runs δ (afterChoice r o chosen) (k o) f out → Host.normalOrThrow out = true) :
    Host.normalOrThrow out = true := by
  cases (prepare_iff.mp run).2.2 with
  | globalFailed made => exact (global_valid (global_iff.mpr made)).1
  | thisFailed made choice =>
    have ok := (global_valid (global_iff.mpr made)).2 rfl
    rw [abrupt_kind (β := ObjectId)]
    exact (this_valid ok (this_iff.mpr choice)).1
  | ready made choice fresh next => exact cont _ _ _ made choice fresh next

end Ecma262.Runtime.HostLayer
