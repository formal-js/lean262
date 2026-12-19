module

public import Ecma262.Runtime.FundamentalConstructors.Prototypes
public import Ecma262.Runtime.FundamentalConstructors.Function
public import Ecma262.Runtime.ErrorFamilies.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FundamentalConstructors
open Grammar Grammar.SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {δ : Dispatch}
  {policy : Option Sort.Policy} {h mid final : Heap} {k : Kind} {fn target : ObjectId}
  {args : List Value} {recv : Value}

theorem Installed.call (installed : Installed r h k) :
    let d := ecmaDispatch initial opts host policy
    Runs d h (Runtime.call (.object (k.ctor r)) recv args) final out ↔
      Runs d h (boundary k r (onCall k r args opts)) final out := by
  intro d
  refine Iff.trans ?_ (installed.invokeCall (recv := recv))
  obtain ⟨cell,found,_,_,callable,_⟩ := installed.present
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨_,seen,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases Option.some.inj (seen.symm.trans found)
      simpa only [Program.bind,callable,ite_true] using rest
  · intro run
    refine .step (.read found) ?_
    simpa only [Program.bind,callable,ite_true] using run

/-- Both ordinary calls of Function and direct construction use the
same arguments, authorization, syntax checks, allocation and exception
exposure. Object has the same equivalence, including its identity case. -/
theorem call_construct (installed : Installed r h k)
    (which : k = .object ∨ k = .function) :
    let d := ecmaDispatch initial opts host policy
    Runs d h (Runtime.call (.object (k.ctor r)) recv args) final out ↔
      Runs d h (objectResult (construct (k.ctor r) args)) final out := by
  intro d
  have raw : onCall k r args opts = objectResult (onNew k r args (k.ctor r) opts) := by
    rcases which with rfl|rfl
    · exact direct_object ..
    · exact function_direct ..
  have same (u : Heap) (answer : Outcome ObjectId) :
      Runs d h (construct (k.ctor r) args) u answer ↔
      Runs d h (boundary k r (onNew k r args (k.ctor r) opts)) u answer :=
    installed.construct (target := none)
  have wrap (p : Program ObjectId) :
      boundary k r (objectResult p) = objectResult (boundary k r p) :=
    ErrorFamilies.wrap r (k.ctor r) p
  refine Iff.trans (installed.call (recv := recv) (args := args)) ?_
  rw [raw,wrap]
  simp only [objectResult,Bind.bind,Conventions.question_iff,same]
  rfl

private def Switch (h final : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.replaceContexts stack,out => final = {h with contexts := stack} ∧ out = .ok ()
  | _,_,_ => True

private theorem switched {op : Command α} (e : Executes δ h op final out) :
    Switch h final op out := by
  cases e <;> try exact True.intro
  exact ⟨rfl,rfl⟩

theorem success {p : Program α} :
    Runs δ h (boundary k r p) final (.ok result) ↔
      ∃ after, Runs δ (entered h r k) p after (.ok result) ∧
        final = {after with contexts := h.contexts} := by
  constructor
  · intro run
    cases run with
    | step cmd more =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases more with
      | step push more =>
        obtain ⟨rfl,rfl⟩ := switched push
        dsimp only [Program.bind] at more
        obtain ⟨_,_,raw,tail⟩ := SourceSuccess.bind_ok more
        cases tail with
        | step pop endRun =>
          obtain ⟨rfl,rfl⟩ := switched pop
          cases endRun
          have inside := SourceSuccess.uncapture raw
          unfold exposeThrow at inside
          obtain ⟨_,out,captured,ret⟩ := SourceSuccess.bind_ok inside
          cases out with
          | ok value =>
            cases ret
            exact ⟨_,SourceSuccess.uncapture captured,rfl⟩
          | error err =>
            obtain ⟨_,_,_,fail⟩ := SourceSuccess.bind_ok ret
            cases fail
  · rintro ⟨_,run,rfl⟩
    exact withContext_restores _ _ _ _ _ _ (run.expose_normal r)

/-- Normal completion through the actual built-in dispatch fixes the
closure's code, scope, name, length, target-selected parent, own
prototype and back reference. -/
theorem function_created (installed : Installed r h .function)
    (run : Runs (ecmaDispatch initial opts host policy) h
      (construct r.functionConstructor args nt) final (.ok fn)) :
    ∃ texts bodyText, ∃ src : DynamicSource .normal texts bodyText,
      ∃ approved p b expr before parent,
        DynamicAccepted (sourceFeatures r opts) src p b expr ∧
        DynamicAudit.Translated r .normal p b expr opts ∧
        Runs (ecmaDispatch initial opts host policy) approved
          (getPrototypeFromConstructor r (nt.getD r.functionConstructor) Realm.functionProto)
          before (.ok parent) ∧
        Initialized r before final fn parent src.full p b := by
  obtain ⟨after,inner,rfl⟩ := success.mp (installed.construct.mp run)
  obtain ⟨_,_,src,_,_,_,_,_,_,checked,translated,lookup,ok⟩ := function_result inner
  exact ⟨_,_,src,_,_,_,_,_,_,checked,translated,lookup,ok.fresh,ok.instanceData⟩

open ReferenceRecords in
/-- The superclass is resolved before arguments. The intrinsic's
constructor check and the forwarding of the derived NewTarget take
place after the arguments have been evaluated. -/
theorem super_call {caller : Realm} {arguments : Arguments} {start : Heap} {env : EnvId} {frame : FunctionEnv}
    (installed : Installed r start k)
    (scope : EnvironmentRecords.CurrentThis h env (.function frame))
    (nt : frame.newTarget = some target)
    (superclass : method (ecmaDispatch initial opts host policy) frame.functionObject .getProto
      h mid (.ok (some (k.ctor r))))
    (actual : Runs (ecmaDispatch initial opts host policy) mid arguments start (.ok args))
    (action : followed
      (run (ecmaDispatch initial opts host policy) (boundary k r (onNew k r args target opts)))
      (initializeThis (ecmaDispatch initial opts host policy) caller) start final out) :
    Runs (ecmaDispatch initial opts host policy) h (superCall caller arguments) final out := by
  obtain ⟨c,found,_,_,_,enabled,_⟩ := installed.present
  change run _ _ _ _ _
  rw [run_superCall]
  refine .inl ⟨h,.object target,⟨env,frame,scope,rfl,by simp [nt]⟩,?_⟩
  rw [fromTarget]
  refine .inl ⟨mid,.object (k.ctor r),⟨_,_,scope,.inl ⟨_,_,superclass,rfl,rfl⟩⟩,?_⟩
  refine .inl ⟨start,args,actual,.inl ⟨start,true,
    .inl ⟨start,c,⟨_,found,rfl,rfl⟩,rfl,by rw [enabled]⟩,?_⟩⟩
  rcases action with ⟨later,o,made,init⟩|⟨err,raised,eq⟩
  · exact .inl ⟨later,o,Conventions.method_iff.mp
      ((installed.construct (target := some target)).mpr made),init⟩
  · exact .inr ⟨err,Conventions.method_iff.mp
      ((installed.construct (target := some target)).mpr raised),eq⟩

theorem symbol_super {arguments : Arguments} {start : Heap} {env : EnvId} {frame : FunctionEnv}
    (installed : Installed r start .symbol)
    (scope : EnvironmentRecords.CurrentThis h env (.function frame))
    (nt : frame.newTarget = some target)
    (superclass : ReferenceRecords.method (ecmaDispatch initial opts host policy)
      frame.functionObject .getProto h mid (.ok (some r.symbolConstructor)))
    (actual : Runs (ecmaDispatch initial opts host policy) mid arguments start (.ok args))
    (free : start.objects error = none) (caller : Realm) :
    Runs (ecmaDispatch initial opts host policy) h (superCall caller arguments)
      (start.set error (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object error))) := by
  apply super_call installed scope nt superclass actual
  exact .inr ⟨_,(installed.construct (target := some target)).mp
    (symbol_new installed free args (some target)),rfl⟩

/-- Choosing %Object% itself as the argument gives a concrete
non-ordinary result. It was already present, it is callable, and the
entire heap is unchanged by this use of new Object. -/
theorem object_counterexample (installed : Installed r h .object) :
    ∃ c, h.objects r.objectConstructor = some c ∧ c.flavor ≠ .ordinary ∧
      c.callable = true ∧ Runs (ecmaDispatch initial opts host policy) h
        (construct r.objectConstructor [.object r.objectConstructor]) h (.ok r.objectConstructor) := by
  obtain ⟨c,found,_,flavor,callable,_⟩ := installed.present
  exact ⟨c,found,by rw [flavor]; intro bad; contradiction,callable,
    (existing installed r.objectConstructor [] .undefined).1⟩

/-- Conversely, every normally completed Boolean construction, with
any NewTarget, installs exactly one fresh initialized Boolean wrapper
after obtaining the parent. The getter may have changed the heap. -/
theorem boolean_result (installed : Installed r h .boolean)
    (run : Runs (ecmaDispatch initial opts host policy) h
      (construct r.booleanConstructor args nt) final (.ok fn)) :
    let b := (argument args 0).toBoolean r.options.web
    ∃ after parent, Runs (ecmaDispatch initial opts host policy) (entered h r .boolean)
      (getPrototypeFromConstructor r (nt.getD r.booleanConstructor) Realm.booleanProto)
      after (.ok parent) ∧ after.objects fn = none ∧
      final = {booleanHeap after fn parent b with contexts := h.contexts} ∧
      final.objects fn = some (Instances.wrapper parent (.boolean b)) := by
  intro b
  obtain ⟨_,inside,rfl⟩ := success.mp (installed.construct.mp run)
  simp only [onNew,boxed] at inside
  obtain ⟨_,obj,make,rest⟩ := SourceSuccess.bind_ok inside
  obtain ⟨after,parent,lookup,fresh,rfl⟩ := Instances.constructor_iff.mp make
  obtain ⟨_,_,read,tail⟩ := SourceSuccess.bind_ok rest
  obtain ⟨_,found,rfl,eq⟩ := EnvironmentRecords.issued read
  cases eq
  rw [Heap.get_set] at found
  cases found
  obtain ⟨_,_,write,done⟩ := SourceSuccess.bind_ok tail
  cases done
  change ReferenceRecords.run _ (Runtime.write _ _) _ _ _ at write
  rw [ReferenceRecords.run_write] at write
  obtain ⟨_,rfl,_⟩ := write
  exact ⟨after,parent,lookup,fresh,rfl,Heap.get_set ..⟩

theorem symbol_call (installed : Installed r h .symbol) {s : SymbolId}
    (run : Runs (ecmaDispatch initial opts host policy) h
      (Runtime.call (.object r.symbolConstructor) recv args) final (.ok (.symbol s))) :
    h.symbolAllocated s = false ∧ final.symbolAllocated s = true ∧
    ∃ after desc, Runs (ecmaDispatch initial opts host policy) (entered h r .symbol)
      (description r (argument args 0)) after (.ok desc) ∧
      final.symbolDescriptions s = desc ∧ final.registry = after.registry := by
  obtain ⟨_,inside,rfl⟩ := success.mp (installed.call.mp run)
  exact fresh_symbol inside

end Ecma262.Runtime.FundamentalConstructors
