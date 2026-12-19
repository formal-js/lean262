module

public import Ecma262.Runtime.JSONAudit.Installation
public import Ecma262.Runtime.BufferConstructors.Creation
public import Ecma262.Runtime.CollectionAbruptBase
public import Ecma262.Runtime.GlobalAudit.Evaluation
public import Ecma262.Runtime.JSONAgreement
public import Ecma262.Runtime.JSONStringProof

@[expose] public section

namespace Ecma262.Runtime.JSONAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open StandardObjects
open WeakConstructors (Entry enter wrap)
open ReferenceRecords
open CollectionAbrupt (expose_error Published)
variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {o p fn err : ObjectId} {c : Cell} {op : Method} {args : List Value}
  {target value recv name : Value} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

def runMethod (r : Realm) (op : Method) (args : List Value) : Program Value :=
  match op with
  | .parse => JSON.parse r (argument args 0) (argument args 1)
  | .stringify => JSON.stringify r (argument args 0) (argument args 1) (argument args 2)
  | .rawJSON => JSON.rawJSON r (argument args 0)
  | .isRawJSON => JSON.isRawJSON (argument args 0)

theorem Installed.object (installed : Installed r h) (args : List Value) (recv : Value) (nt : ObjectId) :
    Runs δ h (isCallable (.object r.jsonObject)) h (.ok false) ∧
    Runs δ h (isConstructor (.object r.jsonObject)) h (.ok false) ∧
    Runs δ h (call (.object r.jsonObject) recv args) h (.error (.fault .typeError)) ∧
    ∀ stack c, h.objects r.jsonObject = some c →
      (ecmaDispatch initial opts host policy).body stack r.jsonObject c (.construct args nt) = none ∧
      (ecmaDispatch initial opts host policy).body stack r.jsonObject c (.call recv args) = none := by
  obtain ⟨c,live,flavor,none,_,_,notFn,notCtor⟩ := installed.ordinary
  refine ⟨.step (.read live) ?_,.step (.read live) ?_,.step (.read live) ?_,?_⟩
  · simp only [Program.bind,notFn]; exact .done
  · simp only [Program.bind,notCtor]; exact .done
  · simp only [Program.bind,notFn]; exact .done
  · intro stack obj seen
    cases Option.some.inj (live.symm.trans seen)
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,none,ordinaryBody]

theorem Installed.read {k : Key} (installed : Installed r h)
    (desc : own h r.jsonObject k = some ⟨.data value writable,en,config⟩) :
    Runs (ecmaDispatch initial opts host policy) h
      (get r.jsonObject k) h (.ok value) := by
  obtain ⟨c,live,flavor,plain,_⟩ := installed.ordinary
  simp only [own,live,Option.bind_some] at desc
  refine .step (.invoke live
    (body := ordinaryGet r.jsonObject k (.object r.jsonObject)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody]
  refine .step (.invoke live (body := .done (some ⟨.data value writable,en,config⟩)) ?_ .done) .done
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody,desc]

theorem Installed.lookup (installed : Installed r h) (op : Method) :
    ∃ fn, Runs (ecmaDispatch initial opts host policy) h (get r.jsonObject (.str (label op)))
      h (.ok (.object fn)) ∧ Link r h op fn := by
  obtain ⟨fn,link⟩ := installed.methods op
  exact ⟨_,installed.read link.1,link⟩

theorem Installed.tag_read (installed : Installed r h) :
    Runs (ecmaDispatch initial opts host policy) h (get r.jsonObject (.sym r.tagSymbol))
      h (.ok (.string (lit "JSON"))) :=
  installed.read installed.tag

theorem Link.call_iff (link : Link r h op fn) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) recv args) final out ↔
    Runs (ecmaDispatch initial opts host policy) h (wrap r fn (runMethod r op args)) final out :=
  by cases op <;> exact link.2.call_iff

/-- Normal and abrupt calls are distinguished at the public call boundary.
A pending internal fault is reified in the built-in's own realm, whereas an
exception already thrown by user code keeps its identity and heap effects. -/
def observed (δ : Dispatch) (r : Realm) (h : Heap) (fn : ObjectId) (op : Method)
    (args : List Value) (final : Heap) : Outcome Value → Prop
  | .ok v => ∃ last, Runs δ (enter h r fn) (runMethod r op args) last (.ok v) ∧
      final = {last with contexts := h.contexts}
  | .error e => ∃ mid last reason, Runs δ (enter h r fn) (runMethod r op args) mid (.error reason) ∧
      Published r mid reason last e ∧ final = {last with contexts := h.contexts}

theorem Link.observed_iff (link : Link r h op fn) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object fn) recv args) final out ↔
      observed (ecmaDispatch initial opts host policy) r h fn op args final out := by
  rw [link.call_iff,wrap,GlobalAudit.restored]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,observed,enter]
  | error e =>
    simp only [expose_error,observed,enter]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem Installed.dispatch (installed : Installed r h) (op : Method) :
    let d := ecmaDispatch initial opts host policy
    ∃ fn, Runs d h (get r.jsonObject (.str (label op))) h (.ok (.object fn)) ∧
      ∀ recv args final out, Runs d h (call (.object fn) recv args) final out ↔
        observed d r h fn op args final out := by
  obtain ⟨fn,found,link⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy) op
  exact ⟨fn,found,fun _ _ _ _ => link.observed_iff⟩

def Public (δ : Dispatch) (r : Realm) (h : Heap) (op : Method)
    (args : List Value) (final : Heap) (out : Outcome Value) : Prop :=
  ∃ fn, Runs δ h (get r.jsonObject (.str (label op))) h (.ok (.object fn)) ∧
    Runs δ h (call (.object fn) (.object r.jsonObject) args) final out

theorem Installed.ok (installed : Installed r h)
    (action : ∀ fn, Runs (ecmaDispatch initial opts host policy) (enter h r fn)
      (runMethod r op args) (enter final r fn) (.ok value))
    (same : final.contexts = h.contexts) :
    Public (ecmaDispatch initial opts host policy) r h op args final (.ok value) := by
  obtain ⟨fn,found,link⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy) op
  refine ⟨fn,found,link.observed_iff.mpr ⟨enter final r fn,?_,?_⟩⟩
  · exact action fn
  · rw [← same]; rfl

theorem Installed.fault (installed : Installed r h) (fresh : h.objects err = none)
    (action : ∀ fn, Runs (ecmaDispatch initial opts host policy) (enter h r fn)
      (runMethod r op args) (enter h r fn) (.error (.fault kind))) :
    Public (ecmaDispatch initial opts host policy) r h op args
      (h.set err (errorCell (r.errorProto (.native kind)))) (.error (.thrown (.object err))) := by
  obtain ⟨fn,found,link⟩ := installed.lookup (initial := initial) (opts := opts)
    (host := host) (policy := policy) op
  exact ⟨fn,found,link.call_iff.mpr (withContext_restores _ _ _ _ _ _ ((action fn).expose_fault r fresh))⟩

theorem Installed.after (installed : Installed r h)
    (same : ∀ id, h.objects id ≠ none → final.objects id = h.objects id) : Installed r final := by
  have prop {i k value} (found : own h i k = some value) : own final i k = some value := by
    unfold own at *
    rw [same i (by intro no; rw [no] at found; contradiction)]
    exact found
  refine ⟨prop installed.global,prop installed.tag,?_,?_⟩
  · obtain ⟨c,seen,rest⟩ := installed.ordinary
    exact ⟨c,(same _ (by simp [seen])).trans seen,rest⟩
  · intro op
    obtain ⟨fn,desc,entry⟩ := installed.methods op
    obtain ⟨_,atFn,_⟩ := entry.live
    exact ⟨fn,prop desc,entry.after (same fn (by simp [atFn]))⟩

theorem Installed.fresh (installed : Installed r h) (space : h.objects o = none) (obj : Cell) :
    Installed r (h.set o obj) :=
  installed.after (fun i live => Heap.get_other h o i obj (by rintro rfl; exact live space))

theorem Link.parse {text : JSString} (link : Link r h .parse fn)
    (valid : Grammar.JSONText.Text (UTF16.stringToCodePoints text))
    (parsed : Grammar.ASI.RefinedText {} .Script [] (JSON.Script.wrapped text) node) :
    Runs (ecmaDispatch initial opts host policy) h
      (call (.object fn) recv (.string text :: reviver :: rest)) final out ↔
    Runs (ecmaDispatch initial opts host policy) h
      (wrap r fn (JSON.Script.parseFromScript r node reviver)) final out := by
  rw [link.call_iff,← JSONAgreement.parse r text valid parsed]
  rfl

theorem Installed.invalid (installed : Installed r h) (fresh : h.objects err = none)
    (bad : ¬Grammar.JSONText.Text (UTF16.stringToCodePoints s)) (reviver : Value) :
    Public (ecmaDispatch r) r h .parse [.string s,reviver]
      (h.set err (errorCell (r.errorProto (.native .syntaxError)))) (.error (.thrown (.object err))) := by
  apply installed.fault fresh
  intro fn
  change Runs _ _ (JSON.parse r (.string s) reviver) _ _
  rcases JSONAgreement.all_inputs r s with invalid | ⟨_,_,d,_⟩
  · rw [invalid.2]
    exact .done
  · exact (bad d.text).elim

end Ecma262.Runtime.JSONAudit
