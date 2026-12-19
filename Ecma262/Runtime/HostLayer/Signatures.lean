module

public import Ecma262.Runtime.HostLayer.Initialization
public import Ecma262.Runtime.HostLayer.Callbacks
public import Ecma262.Runtime.HostLayer.Source
public import Ecma262.Runtime.HostLayer.Jobs
public import Ecma262.Runtime.DynamicImport

@[expose] public section

namespace Ecma262.Runtime.HostLayer
open Grammar StandardObjects RealmStages
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

/-- Hooks realized by effectful programs. Loading returns the host's
internal synchronous or deferred decision to the caller. The eventual
module completion is distinct from the completion of the hook. -/
inductive Hook : {α : Type} → Program α → Prop where
  | callJob : Hook (hostCallJobCallback browser cb recv args)
  | promise : Hook (Program.issue (.enqueuePromise job realm))
  | timeout : Hook (Program.issue (.enqueueWaitTimeout r position record delay))
  | compile : Hook (Program.issue (.ensureCompile req))
  | finalize : Hook (hostFinalizeImportMeta obj m)
  | eval : Hook (codeForEval (.object obj))
  | properties : Hook (hostGetImportMetaProperties m)
  | grow : Hook (hostGrowSharedArrayBuffer obj length)
  | source : Hook (Program.issue (.sourceAvailable fn))
  | load : Hook (hostLoadImportedModule ref req hostDefined)
  | attributes : Hook (Program.issue .supportedAttributes)
  | make : Hook (hostMakeJobCallback browser fn)
  | tracker : Hook (rejectionTracker obj handled)
  | resize : Hook (hostResizeArrayBuffer obj length)
  | initializeRealm : Hook (initializeHostDefinedRealm r hooks lp la ld)
  | privateElement : Hook (hostEnsureCanAddPrivateElement obj)

variable {δ : Dispatch} {h f : Heap} {p : Program α} {out : Outcome α}

/-- Failure of an internal signature used by one of the hooks. The
witness includes a real run of the offending dependency. No host
preparation or cleanup procedure appears as a possible culprit. -/
inductive InvalidDependency (δ : Dispatch) (h f : Heap) : Prop where
  | body (prepared : Prepared δ browser h cb recv args start token)
      (found : start.objects cb.callback = some cell) (callable : cell.callable = true)
      (chosen : δ.body start.contexts cb.callback cell (.call recv args) = some body)
      (run : Runs δ start body completedHeap (.error (.returned v)))
      (cleanup : Restored δ browser cb recv args token completedHeap (.error (.returned v)) f) :
      InvalidDependency δ h f
  | intrinsics (exec : Runs δ h (core r (options hooks lp la ld)) f (.error (.returned v))) :
      InvalidDependency δ h f
  | bindings (start : Runs δ h (core r (options hooks lp la ld)) intrinsics (.ok ()))
      (realmFresh : intrinsics.realms r.identity = none) (owner : r.agentSignifier = δ.host.agentSignifier)
      (made : Created δ r hooks (entered r intrinsics) mid (.ok ()))
      (choice : Chosen δ r hooks mid chosen (.ok o)) (fresh : chosen.envs r.globalEnv = none)
      (exec : Runs δ (afterChoice r o chosen) (install r hooks o) f (.error (.returned v))) :
      InvalidDependency δ h f

theorem ok_only {α} {result : Outcome α} (ok : result.isOk = true) :
    Host.normalOrThrow result = true := by cases result <;> first | rfl | contradiction

theorem diagnose (site : Hook p) (run : Runs δ h p f out)
    (bad : Host.normalOrThrow out ≠ true) : InvalidDependency δ h f := by
  cases site
  case callJob =>
    obtain ⟨start,token,finish,prepared,⟨cell,live,effect⟩,cleanup⟩ := callback_iff.mp run
    split at effect
    next yes =>
      obtain ⟨_,chosen,body⟩ := effect
      rcases out with (_|_|_)|_ <;> try exact False.elim (bad rfl)
      exact .body prepared live yes chosen body cleanup
    next =>
      rw [effect.2] at bad
      exact False.elim (bad rfl)
  case initializeRealm =>
    rw [initialize_eq,Conventions.question_iff] at run
    rcases run with ⟨_,_,start,prep⟩|⟨e,exec,rfl⟩
    · obtain ⟨realmFresh,owner,trace⟩ := prepare_iff.mp prep
      cases trace with
      | globalFailed made => exact False.elim (bad (global_valid (global_iff.mpr made)).1)
      | thisFailed made choice =>
        have ok := (global_valid (global_iff.mpr made)).2 rfl
        rw [abrupt_kind (β := ObjectId)] at bad
        exact False.elim (bad (this_valid ok (this_iff.mpr choice)).1)
      | ready made choice fresh steps =>
        rcases Conventions.question_iff.mp steps with ⟨_,_,_,last⟩|⟨e,exec,rfl⟩
        · exact False.elim (bad (checked_iff.mp last).2)
        · cases e <;> try exact False.elim (bad rfl)
          exact .bindings start realmFresh owner made choice fresh exec
    · cases e <;> try exact False.elim (bad rfl)
      exact .intrinsics exec
  case privateElement => exact False.elim (bad (private_normalOrThrow run))
  case make =>
    obtain ⟨_,rfl,_⟩ := JobCallback.preserves_function run
    exact False.elim (bad rfl)
  case compile => exact False.elim (bad (compile_normalOrThrow run))
  case eval => rw [(Source.eval.mp run).2] at bad; exact False.elim (bad rfl)
  all_goals
    apply False.elim
    apply bad
    first | exact issue run | exact ok_only (issue run)


/-- Conversely, these dependency failures can all be exposed by a real
hook invocation. This direction includes the realm ownership and fresh
record conditions, plus both halves of the host's callback protocol. -/
theorem exhibit (invalid : InvalidDependency δ h f) :
    ∃ α, ∃ p : Program α, ∃ v, Hook p ∧ Runs δ h p f (.error (.returned v)) := by
  cases invalid with
  | body prepared found callable chosen run cleanup =>
    exact ⟨_,_,_,.callJob,callback_iff.mpr
      ⟨_,_,_,prepared,⟨_,found,by rw [ite_eq_left callable]; exact ⟨_,chosen,run⟩⟩,cleanup⟩⟩
  | @intrinsics r hooks lp la ld v exec =>
    refine ⟨Unit,initializeHostDefinedRealm r hooks lp la ld,v,.initializeRealm,?_⟩
    rw [initialize_eq]
    exact exec.bind_abrupt
  | @bindings r hooks lp la ld intrinsics mid chosen o v start realmFresh owner made choice fresh exec =>
    refine ⟨Unit,initializeHostDefinedRealm r hooks lp la ld,v,.initializeRealm,?_⟩
    rw [initialize_eq]
    apply Runs.bind_normal start
    exact prepare_iff.mpr ⟨realmFresh,owner,.ready made choice fresh
      (Runs.bind_abrupt (k := fun _ => checked (hooks.addProperties r)) exec)⟩

theorem signatures_iff : (∀ {α} {p : Program α} {out}, Hook p → Runs δ h p f out →
    Host.normalOrThrow out = true) ↔ ¬InvalidDependency δ h f := by
  constructor
  · intro good invalid
    obtain ⟨_,_,_,site,run⟩ := exhibit invalid
    have valid := good site run
    contradiction
  · intro valid _ _ _ site run
    exact Classical.byContradiction fun bad => valid (diagnose site run bad)

end Ecma262.Runtime.HostLayer
