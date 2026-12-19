module

public import Ecma262.Runtime.HostLayer.Preparation

@[expose] public section

namespace Ecma262.Runtime.HostLayer
open RealmStages StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {δ : Dispatch} {h f : Heap} {r : Realm} {hooks : RealmHooks} {lp la ld : Bool}
    {out : Outcome Unit}

def install (r : Realm) (hooks : RealmHooks) (o : ObjectId) :=
  setDefaultGlobalBindings r o hooks.legacyBuiltins hooks.sharedAccess

def complete (r : Realm) (hooks : RealmHooks) (o : ObjectId) :=
  Program.bind (install r hooks o) fun _ => checked (hooks.addProperties r)

theorem initialize_eq :
    initializeHostDefinedRealm r hooks lp la ld =
    Program.bind (core r (options hooks lp la ld)) fun _ =>
      hooks.prepare r (complete r hooks) := rfl

/-- Successful initialization separates host effects from standard bindings.
In particular the final customization is executed only after the complete
default property installation with the actual value chosen for globalThis. -/
theorem initialize_iff :
    Runs δ h (initializeHostDefinedRealm r hooks lp la ld) f (.ok ()) ↔
    ∃ intrinsics mid chosen o installed,
      Runs δ h (core r (options hooks lp la ld)) intrinsics (.ok ()) ∧
      intrinsics.realms r.identity = none ∧ r.agentSignifier = δ.host.agentSignifier ∧
      Created δ r hooks (entered r intrinsics) mid (.ok ()) ∧
      Chosen δ r hooks mid chosen (.ok o) ∧ chosen.envs r.globalEnv = none ∧
      Runs δ (afterChoice r o chosen) (install r hooks o) installed (.ok ()) ∧
      Runs δ installed (hooks.addProperties r) f (.ok ()) := by
  rw [initialize_eq,Conventions.question_iff]
  constructor
  · rintro (⟨intrinsics,_,start,prep⟩|⟨_,_,eq⟩)
    · obtain ⟨fresh,owner,mid,chosen,o,made,choice,free,steps⟩ := prepared_iff.mp prep
      rcases Conventions.question_iff.mp steps with ⟨_,_,bindings,tail⟩|⟨_,_,eq⟩
      · exact ⟨intrinsics,mid,chosen,o,_,start,fresh,owner,made,choice,free,bindings,
          (checked_iff.mp tail).1⟩
      · contradiction
    · contradiction
  · rintro ⟨intrinsics,mid,chosen,o,installed,start,fresh,owner,made,choice,free,bindings,tail⟩
    exact .inl ⟨_,(),start,prepared_iff.mpr ⟨fresh,owner,mid,chosen,o,made,choice,free,
      Runs.bind_normal (k := fun _ => checked (hooks.addProperties r)) bindings
        (checked_ok tail)⟩⟩

/-- Even with arbitrary host programs, an illegal completion could only
originate in the standard internal operations, never in a host customization. -/
theorem initialize_valid
    (create : ∀ a, Runs δ h (core r (options hooks lp la ld)) f a → Host.normalOrThrow a = true)
    (bindings : ∀ intrinsics mid chosen o,
      Runs δ h (core r (options hooks lp la ld)) intrinsics (.ok ()) →
      Created δ r hooks (entered r intrinsics) mid (.ok ()) →
      Chosen δ r hooks mid chosen (.ok o) → chosen.envs r.globalEnv = none →
      ∀ a, Runs δ (afterChoice r o chosen) (install r hooks o) f a → Host.normalOrThrow a = true)
    (run : Runs δ h (initializeHostDefinedRealm r hooks lp la ld) f out) :
    Host.normalOrThrow out = true := by
  rw [initialize_eq,Conventions.question_iff] at run
  rcases run with ⟨intrinsics,_,start,prep⟩|⟨_,bad,rfl⟩
  · apply prepare_valid prep
    intro mid chosen o made choice fresh next
    rcases Conventions.question_iff.mp next with ⟨_,_,_,last⟩|⟨_,bad,rfl⟩
    · exact (checked_iff.mp last).2
    · exact bindings _ _ _ _ start made choice fresh _ bad
  · exact create _ bad

end Ecma262.Runtime.HostLayer
