module

public import Ecma262.Runtime.ReflectAuditEffects
public import Ecma262.Runtime.BufferConstructors.Creation
public import Ecma262.Runtime.CollectionAbruptBase
public import Ecma262.Runtime.GlobalAudit.Evaluation

@[expose] public section

namespace Ecma262.Runtime.ReflectAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open StandardObjects
open WeakConstructors (Entry enter wrap)
open ReferenceRecords
open CollectionAbrupt (expose_error Published)
variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {o p fn err : ObjectId} {c : Cell} {op : ReflectMethod} {args : List Value}
  {target value recv name : Value} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

theorem Installed.object (installed : Installed r h) (args : List Value) (recv : Value) (nt : ObjectId) :
    Runs δ h (isCallable (.object r.reflectObject)) h (.ok false) ∧
    Runs δ h (isConstructor (.object r.reflectObject)) h (.ok false) ∧
    Runs δ h (call (.object r.reflectObject) recv args) h (.error (.fault .typeError)) ∧
    ∀ stack c, h.objects r.reflectObject = some c →
      (ecmaDispatch initial opts host policy).body stack r.reflectObject c (.construct args nt) = none ∧
      (ecmaDispatch initial opts host policy).body stack r.reflectObject c (.call recv args) = none := by
  obtain ⟨c,live,flavor,none,_,_,notFn,notCtor⟩ := installed.ordinary
  refine ⟨.step (.read live) ?_,.step (.read live) ?_,.step (.read live) ?_,?_⟩
  · simp only [Program.bind,notFn]; exact .done
  · simp only [Program.bind,notCtor]; exact .done
  · simp only [Program.bind,notFn]; exact .done
  · intro stack obj seen
    cases Option.some.inj (live.symm.trans seen)
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,none,ordinaryBody]

theorem Installed.read {k : Key} (installed : Installed r h)
    (desc : own h r.reflectObject k = some ⟨.data value writable,en,config⟩) :
    Runs (ecmaDispatch initial opts host policy) h
      (get r.reflectObject k) h (.ok value) := by
  obtain ⟨c,live,flavor,plain,_⟩ := installed.ordinary
  simp only [own,live,Option.bind_some] at desc
  refine .step (.invoke live
    (body := ordinaryGet r.reflectObject k (.object r.reflectObject)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody]
  refine .step (.invoke live (body := .done (some ⟨.data value writable,en,config⟩)) ?_ .done) .done
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody,desc]

theorem Installed.lookup (installed : Installed r h) (op : ReflectMethod) :
    ∃ fn, Runs (ecmaDispatch initial opts host policy) h (get r.reflectObject (.str (label op)))
      h (.ok (.object fn)) ∧ Link r h op fn := by
  obtain ⟨fn,link⟩ := installed.methods op
  exact ⟨_,installed.read link.1,link⟩

theorem Installed.tag_read (installed : Installed r h) :
    Runs (ecmaDispatch initial opts host policy) h (get r.reflectObject (.sym r.tagSymbol))
      h (.ok (.string (lit "Reflect"))) :=
  installed.read installed.tag

theorem Link.call_iff (link : Link r h op fn) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) recv args) final out ↔
    Runs (ecmaDispatch initial opts host policy) h (wrap r fn (reflectMethod r op args)) final out :=
  link.2.call_iff

/-- Normal and abrupt calls are distinguished at the public call boundary.
A pending internal fault is reified in the built-in's own realm, whereas an
exception already thrown by user code keeps its identity and heap effects. -/
def observed (δ : Dispatch) (r : Realm) (h : Heap) (fn : ObjectId) (op : ReflectMethod)
    (args : List Value) (final : Heap) : Outcome Value → Prop
  | .ok v => ∃ last, raw δ r op args (enter h r fn) last (.ok v) ∧
      final = {last with contexts := h.contexts}
  | .error e => ∃ mid last reason, raw δ r op args (enter h r fn) mid (.error reason) ∧
      Published r mid reason last e ∧ final = {last with contexts := h.contexts}

theorem Link.observed_iff (link : Link r h op fn) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) recv args) final out ↔
      observed (ecmaDispatch initial opts host policy) r h fn op args final out := by
  rw [link.call_iff,wrap,GlobalAudit.restored]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,observed,← exact_steps,run,enter]
  | error e =>
    simp only [expose_error,observed,← exact_steps,run,enter]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem Installed.dispatch (installed : Installed r h) (op : ReflectMethod) :
    let d := ecmaDispatch initial opts host policy
    ∃ fn, Runs d h (get r.reflectObject (.str (label op))) h (.ok (.object fn)) ∧
      ∀ recv args final out, Runs d h (call (.object fn) recv args) final out ↔
        observed d r h fn op args final out := by
  obtain ⟨fn,found,link⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy) op
  exact ⟨fn,found,fun _ _ _ _ => link.observed_iff⟩

def Public (δ : Dispatch) (r : Realm) (h : Heap) (op : ReflectMethod)
    (args : List Value) (final : Heap) (out : Outcome Value) : Prop :=
  ∃ fn, Runs δ h (get r.reflectObject (.str (label op))) h (.ok (.object fn)) ∧
    Runs δ h (call (.object fn) (.object r.reflectObject) args) final out

theorem Installed.ok (installed : Installed r h)
    (action : ∀ fn, Runs (ecmaDispatch initial opts host policy) (enter h r fn)
      (reflectMethod r op args) (enter final r fn) (.ok value))
    (same : final.contexts = h.contexts) :
    Public (ecmaDispatch initial opts host policy) r h op args final (.ok value) := by
  obtain ⟨fn,found,link⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy) op
  refine ⟨fn,found,link.observed_iff.mpr ⟨enter final r fn,?_,?_⟩⟩
  · rw [← exact_steps]; exact action fn
  · rw [← same]; rfl

theorem Installed.fault (installed : Installed r h) (fresh : h.objects err = none)
    (action : ∀ fn, Runs (ecmaDispatch initial opts host policy) (enter h r fn)
      (reflectMethod r op args) (enter h r fn) (.error (.fault kind))) :
    Public (ecmaDispatch initial opts host policy) r h op args
      (h.set err (errorCell (r.errorProto (.native kind)))) (.error (.thrown (.object err))) := by
  obtain ⟨fn,found,link⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy) op
  exact ⟨fn,found,link.call_iff.mpr (withContext_restores _ _ _ _ _ _ ((action fn).expose_fault r fresh))⟩

end Ecma262.Runtime.ReflectAudit
