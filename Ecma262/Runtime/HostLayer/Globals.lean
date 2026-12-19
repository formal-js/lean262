module

public import Ecma262.Runtime.HostLayer.Permission
public import Ecma262.Runtime.Intrinsics

@[expose] public section

namespace Ecma262.Runtime.HostLayer
open EnvironmentRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {δ : Dispatch} {h f : Heap} {r : Realm} {hooks : RealmHooks} {obj : ObjectId}
    {out : Outcome Unit} {this : Outcome ObjectId}

def LiveGlobal (r : Realm) (h : Heap) :=
  ∃ c, h.objects r.globalObject = some c ∧ validGlobal c = true

def Live (h : Heap) (o : ObjectId) := ∃ c, h.objects o = some c

def Created (δ : Dispatch) (r : Realm) (hooks : RealmHooks) (h f : Heap)
    (out : Outcome Unit) : Prop :=
  match hooks.createGlobal with
  | none => h.objects r.globalObject = none ∧
    f = h.set r.globalObject (ordinaryWithSlots (some r.objectProto) []) ∧ out = .ok ()
  | some create => Runs δ h (create r) f out ∧ Host.normalOrThrow out = true ∧
    (out = .ok () → LiveGlobal r f)

def Chosen (δ : Dispatch) (r : Realm) (hooks : RealmHooks) (h f : Heap)
    (out : Outcome ObjectId) : Prop :=
  match hooks.createThis with
  | none => f = h ∧ out = .ok r.globalObject
  | some create => Runs δ h (create r) f out ∧ Host.normalOrThrow out = true ∧
    ∀ obj, out = .ok obj → Live f obj

def registered (r : Realm) (h : Heap) : Heap :=
  {h with
    realms := fun i => if i = r.identity then some r else h.realms i
    templates := fun i s => if i = r.identity then none else h.templates i s
    importHistory := fun ref => if ref = .realm r.identity then {} else h.importHistory ref
    randomCounts := fun i => if i = r.identity then 0 else h.randomCounts i}

def Startup (δ : Dispatch) (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .newIntrinsic o c, res => h.objects o = none ∧ f = h.set o c ∧ res = .ok ()
  | _, .registerRealm realm, res => h.realms realm.identity = none ∧
    realm.agentSignifier = δ.host.agentSignifier ∧ f = registered realm h ∧ res = .ok ()
  | _, .replaceContexts stack, res => f = {h with contexts := stack} ∧ res = .ok ()
  | _, _, _ => True

theorem startup {cmd : Command α} {res : Outcome α} (step : Executes δ h cmd f res) :
    Startup δ h f cmd res := by
  cases step <;> try exact True.intro
  case intrinsic => exact ⟨by assumption,rfl,rfl⟩
  case registerRealm => exact ⟨by assumption,by assumption,rfl,rfl⟩
  case replaceContexts => exact ⟨rfl,rfl⟩

theorem global_iff : Runs δ h (hooks.makeGlobal r) f out ↔ Created δ r hooks h f out := by
  unfold RealmHooks.makeGlobal Created
  split <;> rename_i e <;> rw [e]
  next create =>
    rw [show Bind.bind = @Program.bind Unit Unit from rfl,Conventions.question_iff]
    constructor
    · rintro (⟨_,_,make,rest⟩|⟨_,make,rfl⟩)
      · cases rest with
        | step cmd tail =>
          obtain ⟨c,found,rfl,rfl⟩ := evidence cmd
          cases good : validGlobal c <;> simp [Program.bind,good] at tail
          · exact False.elim (impossible tail)
          · cases tail
            exact ⟨(checked_iff.mp make).1,rfl,fun _ => ⟨_,found,good⟩⟩
      · exact ⟨(checked_iff.mp make).1,(checked_iff.mp make).2,by intro e; cases e⟩
    · rintro ⟨exec,ok,live⟩
      cases out with
      | error e => exact .inr ⟨e,checked_iff.mpr ⟨exec,ok⟩,rfl⟩
      | ok u =>
        obtain ⟨c,found,good⟩ := live rfl
        refine .inl ⟨f,(),checked_ok exec,.step (.read found) ?_⟩
        simp [Program.bind,good]
        exact .done
  next =>
    rw [issue_iff]
    constructor
    · intro step
      exact startup step
    · rintro ⟨fresh,rfl,rfl⟩
      exact .intrinsic fresh

theorem this_iff : Runs δ h (hooks.makeThis r) f this ↔ Chosen δ r hooks h f this := by
  unfold RealmHooks.makeThis Chosen
  split <;> rename_i e <;> rw [e]
  next create =>
    rw [show Bind.bind = @Program.bind ObjectId ObjectId from rfl,Conventions.question_iff]
    constructor
    · rintro (⟨_,_,make,rest⟩|⟨_,make,rfl⟩)
      · cases rest with
        | step cmd tail =>
          obtain ⟨c,found,rfl,rfl⟩ := evidence cmd
          cases tail
          refine ⟨(checked_iff.mp make).1,rfl,?_⟩
          intro _ same; cases same
          exact ⟨_,found⟩
      · exact ⟨(checked_iff.mp make).1,(checked_iff.mp make).2,by intro _ e; cases e⟩
    · rintro ⟨exec,ok,live⟩
      cases this with
      | error e => exact .inr ⟨e,checked_iff.mpr ⟨exec,ok⟩,rfl⟩
      | ok o =>
        obtain ⟨_,found⟩ := live o rfl
        exact .inl ⟨f,o,checked_ok exec,.step (.read found) .done⟩
  next =>
    constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done


theorem global_valid (run : Runs δ h (hooks.makeGlobal r) f out) :
    Host.normalOrThrow out = true ∧ (out = .ok () → LiveGlobal r f) := by
  have made := global_iff.mp run
  unfold Created at made
  split at made
  · obtain ⟨_,rfl,rfl⟩ := made
    exact ⟨rfl,fun _ => ⟨_,Heap.get_set _ _ _,rfl⟩⟩
  · exact made.2

theorem this_valid (ok : LiveGlobal r h) (run : Runs δ h (hooks.makeThis r) f this) :
    Host.normalOrThrow this = true ∧ ∀ o, this = .ok o → Live f o := by
  have choice := this_iff.mp run
  unfold Chosen at choice
  split at choice
  · obtain ⟨rfl,rfl⟩ := choice
    refine ⟨rfl,?_⟩
    intro o e; cases e
    obtain ⟨_,found,_⟩ := ok
    exact ⟨_,found⟩
  · exact choice.2

theorem restricted (ok : LiveGlobal r h) : ∃ c, h.objects r.globalObject = some c ∧
    c.callable = false ∧ c.constructor = false ∧
      (∀ data, c.flavor ≠ .proxy data) ∧ (∀ m names, c.flavor ≠ .moduleNamespace m names) := by
  obtain ⟨c,seen,valid⟩ := ok
  refine ⟨c,seen,?_⟩
  simp only [validGlobal,Bool.and_eq_true,Bool.not_eq_true'] at valid
  exact ⟨valid.1.1,valid.1.2,fun data eq => by simp [eq] at valid,
    fun m names eq => by simp [eq] at valid⟩

end Ecma262.Runtime.HostLayer
