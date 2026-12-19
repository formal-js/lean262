module

public import Ecma262.Runtime.ErrorAudit.Installation
public import Ecma262.Runtime.ProxyAudit.Access
public import Ecma262.Runtime.ArrayPublic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ErrorAudit
open ReferenceRecords
open ErrorFamilies (Properties entered initialization run_initialize)
open WeakConstructors (enter wrap)
open CollectionAbrupt (Published expose_error)
open StandardObjects (own Attributes)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {fn o target : ObjectId} {args : List Value}
    {recv : Value} {c : Cell} {op : Op} {δ : Dispatch} {k : ErrorKind}
local notation "dispatch" => ecmaDispatch initial opts host policy

def publicCall (r : Realm) (op : Op) (recv : Value) (args : List Value) : Program Value := do
  call (← get (op.target r) (.str op.name)) recv args

def operation (δ : Dispatch) (r : Realm) (recv : Value) (args : List Value) : Op → Effect Value
  | .isError => followed (slot Cell.hasErrorData (argument args 0)) fun b => success (.boolean b)
  | .display => ErrorFamilies.display δ r recv

theorem run_operation :
    run dispatch (builtinCall r fn op.code recv args opts) =
      operation dispatch r recv args op := by
  cases op with
  | display => exact ErrorFamilies.run_string
  | isError =>
    change run dispatch (Program.bind (isError (argument args 0))
      (fun b => .done (Value.boolean b))) = _
    simp only [operation,run_bind,ErrorFamilies.run_isError,run_done]

theorem lookup (live : Installed r h) (link : Link r h op fn) :
    TemplateAudit.Exact dispatch h (get (op.target r) (.str op.name)) h (.object fn) := by
  have desc := link.1
  cases op
  · obtain ⟨c,seen,code,_⟩ := (live.family .base).function
    simp only [own,Op.target,seen,Option.bind_some,Attributes.data] at desc
    apply ProxyAudit.exact_data seen _ desc
    simp [ecmaDispatch,runtimeDispatch,code,builtinBody,ordinaryBody]
  · obtain ⟨c,seen,flavor,typed,_⟩ := (live.family .base).ordinary
    simp only [own,Op.target,seen,Option.bind_some,Attributes.data] at desc
    apply ProxyAudit.exact_data seen _ desc
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,typed,ordinaryBody]

theorem public_iff (live : Installed r h) (link : Link r h op fn) :
    Runs dispatch h (publicCall r op recv args) final out ↔
      ArrayPublic.observe r fn (operation dispatch r recv args op) h final out := by
  have read := lookup (initial := initial) (opts := opts) (host := host) (policy := policy) live link
  simp only [publicCall,Bind.bind,ProxyAudit.exact_bind read,link.2.call_iff,wrap,GlobalAudit.restored]
  rw [← run_operation (fn := fn)]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,run]
  | error e =>
    simp only [expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem all_methods (live : Installed r h) (op : Op) :
    ∃ fn, Link r h op fn ∧ ∀ recv args final out,
      Runs dispatch h (publicCall r op recv args) final out ↔
        ArrayPublic.observe r fn (operation dispatch r recv args op) h final out := by
  obtain ⟨fn,link⟩ := live.methods op
  exact ⟨fn,link,fun _ _ _ _ => public_iff live link⟩

/-- Deterministic prototype selection for the built-in constructor. The
subclass path instead uses ErrorFamilies.select on the actual NewTarget. -/
theorem selected (props : Properties r h k) :
    ErrorFamilies.select dispatch r k (r.errorConstructor k) h =
      success (r.errorProto k) h := by
  obtain ⟨c,seen,code,_⟩ := props.function
  have desc := props.link
  simp only [own,seen,Option.bind_some,StandardObjects.constant,Attributes.data] at desc
  have exact : TemplateAudit.Exact dispatch h (get (r.errorConstructor k) (key "prototype"))
      h (.object (r.errorProto k)) := by
    apply ProxyAudit.exact_data seen _ desc
    simp [ecmaDispatch,runtimeDispatch,code,builtinBody,ordinaryBody]
  funext z answer
  rw [← ErrorFamilies.run_select]
  apply propext
  change Runs _ _ (Program.bind (get (r.errorConstructor k) (key "prototype")) _) _ _ ↔ _
  rw [ProxyAudit.exact_bind exact]
  exact ArrayInstances.done_iff

/-- Successful allocation precedes the first observable conversion.
Internal failure materialization uses the built-in realm. Both normal
and exceptional outcomes restore the caller's contexts only. -/
def constructResult (r : Realm) (fn : ObjectId) (body : Effect ObjectId) : Effect ObjectId :=
  fun h z out => match out with
  | .ok v => ∃ f, body (entered r fn h) f (.ok v) ∧ z = {f with contexts := h.contexts}
  | .error e => ∃ f last raw, body (entered r fn h) f (.error raw) ∧
      Published r f raw last e ∧ z = {last with contexts := h.contexts}

theorem construct_iff (code : ErrorFamilies.Code r h fn k) :
    Runs dispatch h (construct fn args (some target)) final out ↔
    constructResult r fn (ErrorFamilies.create dispatch r target k args) h final out := by
  rw [code.construct_iff,ErrorFamilies.active,GlobalAudit.restored]
  have eq : run dispatch (errorConstructor r fn (some target) k args) =
    ErrorFamilies.create dispatch r target k args := ErrorFamilies.run_constructor
  rw [← eq]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,constructResult,entered,run]
  | error e =>
    simp only [expose_error,constructResult,entered,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

def newborn (h : Heap) (r : Realm) (k : ErrorKind) (o : ObjectId) :=
  (entered r (r.errorConstructor k) h).set o (errorCell (r.errorProto k))

private theorem selected_at (props : Properties r h k) :
    let fn := r.errorConstructor k
    let a := entered r fn h
    ErrorFamilies.select dispatch r k fn a = success (r.errorProto k) a := by
  exact selected (h := entered r (r.errorConstructor k) h) (r := r) (k := k)
    ⟨props.name,props.arity,props.link,props.back,props.empty,props.label,props.function,props.ordinary⟩

theorem direct_ok (props : Properties r h k) :
    Runs dispatch h (construct (r.errorConstructor k) args) final (.ok o) ↔
      h.objects o = none ∧ ∃ f, initialization dispatch r k args o (newborn h r k o)
        f (.ok ()) ∧ final = {f with contexts := h.contexts} := by
  change Runs dispatch h (construct (r.errorConstructor k) args (some (r.errorConstructor k))) final _ ↔ _
  rw [props.code.construct_iff args (r.errorConstructor k),ErrorFamilies.active,
    GlobalAudit.restored]
  constructor
  · rintro ⟨_,run,rfl⟩
    obtain ⟨_,_,choose,fresh,body⟩ := ErrorFamilies.created.mp
      (BufferConstructors.exposed_ok.mp run)
    erw [selected_at props] at choose
    obtain ⟨rfl,eq⟩ := choose; cases eq
    exact ⟨fresh,_,body,rfl⟩
  · rintro ⟨fresh,_,body,rfl⟩
    exact ⟨_,Runs.expose_normal r (ErrorFamilies.created.mpr
      ⟨_,_,props.selected,fresh,body⟩),rfl⟩

theorem direct_error (props : Properties r h k) :
    Runs dispatch h (construct (r.errorConstructor k) args) final (.error e) ↔
      ∃ o f last raw, h.objects o = none ∧
        initialization dispatch r k args o (newborn h r k o) f (.error raw) ∧
        Published r f raw last e ∧ final = {last with contexts := h.contexts} := by
  change Runs dispatch h (construct (r.errorConstructor k) args (some (r.errorConstructor k))) final _ ↔ _
  rw [props.code.construct_iff args (r.errorConstructor k),ErrorFamilies.active,
    GlobalAudit.restored]
  constructor
  · rintro ⟨_,go,rfl⟩
    obtain ⟨_,_,run,pub⟩ := expose_error.mp go
    rcases ErrorFamilies.failed.mp run with bad|⟨_,_,_,choose,fresh,body⟩
    · erw [selected_at props] at bad; cases bad.2
    · erw [selected_at props] at choose
      obtain ⟨rfl,eq⟩ := choose; cases eq
      exact ⟨_,_,_,_,fresh,body,pub,rfl⟩
  · rintro ⟨_,_,_,_,fresh,body,pub,rfl⟩
    exact ⟨_,expose_error.mpr ⟨_,_,ErrorFamilies.failed.mpr
      (.inr ⟨_,_,_,props.selected,fresh,body⟩),pub⟩,rfl⟩

/-- Function-call form ignores the receiver. Its only successful results
are fresh object identities, and it preserves thrown values exactly. -/
theorem call_ok (ins : Installed r h) :
    Runs dispatch h (call (.object (r.errorConstructor k)) recv args) final (.ok v) ↔
      ∃ o, v = .object o ∧ h.objects o = none ∧ ∃ f, initialization dispatch r k args o
        (newborn h r k o) f (.ok ()) ∧ final = {f with contexts := h.contexts} := by
  have props := ins.family k
  rw [props.code.call_construct,NativeErrors.asValue,Conventions.question_iff]
  constructor
  · rintro (⟨_,o,ran,done⟩|⟨_,_,eq⟩)
    · cases done; exact ⟨o,rfl,(direct_ok props).mp ran⟩
    · cases eq
  · rintro ⟨o,rfl,ok⟩
    exact .inl ⟨_,_,(direct_ok props).mpr ok,.done⟩

theorem call_error (ins : Installed r h) :
    Runs dispatch h (call (.object (r.errorConstructor k)) recv args) final (.error e) ↔
      ∃ o f last raw, h.objects o = none ∧
        initialization dispatch r k args o (newborn h r k o) f (.error raw) ∧
        Published r f raw last e ∧ final = {last with contexts := h.contexts} := by
  have props := ins.family k
  rw [props.code.call_construct,NativeErrors.asValue,CollectionAbrupt.bind_error]
  constructor
  · rintro (ran|⟨_,_,_,bad⟩)
    · exact (direct_error props).mp ran
    · cases bad
  · exact fun failed => .inl ((direct_error props).mpr failed)

end Ecma262.Runtime.ErrorAudit
