module

public import Ecma262.Runtime.TypedConstructorsAllocation
public import Ecma262.Runtime.BufferConstructors.Creation
public import Ecma262.Runtime.Sharing.Standard

@[expose] public section

namespace Ecma262.Runtime.TypedConstructors
open Buffer StandardObjects
open WeakConstructors (wrap enter active)
open BufferConstructors (Limits)
open CollectionKeys (normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {h mid final : Heap} {r initial : Realm} {δ : Dispatch} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {access : SharedAccess}
    {e : Element} {o b p : ObjectId} {target : Option ObjectId} {n : Nat}
    {args : List Value} {recv : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Record.call_iff (typed : Record r h e) :
    Runs dispatch h (call (.object (r.typedConstructor e)) recv args) final out ↔
    Runs dispatch h (wrap r (r.typedConstructor e) (.raise .typeError)) final out := by
  obtain ⟨c,found,owner,tag,callable,_⟩ := typed.constructor
  have selected : (dispatch).body h.contexts (r.typedConstructor e) c (.call recv args) =
      some (wrap r (r.typedConstructor e) (.raise .typeError)) := by
    simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,Option.map_some,wrap,active]
    rfl
  rw [← StringInstances.invoke_iff found selected]
  change Runs _ _ (Program.bind (read _) (fun c =>
    if c.callable then invoke (r.typedConstructor e) (.call recv args) else .raise .typeError)) _ _ ↔ _
  rw [CollectionKeys.Methods.read_at found,callable,ite_eq_left rfl]

theorem Record.reject_call (typed : Record r h e) (fresh : h.objects o = none)
    (recv : Value) (args : List Value) :
    Runs dispatch h (call (.object (r.typedConstructor e)) recv args)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply typed.call_iff.mpr
  exact withContext_restores _ h ((enter h r (r.typedConstructor e)).set o
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh)

theorem Record.construct_iff (typed : Record r h e) :
    Runs dispatch h (construct (r.typedConstructor e) args target) final out ↔
    Runs dispatch h (wrap r (r.typedConstructor e)
      (typedArrayConstructor r (some e) (some (target.getD (r.typedConstructor e))) args)) final out := by
  obtain ⟨c,found,owner,tag,_,enabled,_⟩ := typed.constructor
  apply StringInstances.invoke_iff found
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,enabled,ite_true,Option.bind_some]
  rfl

theorem Record.created_iff (typed : Record r h e) :
    Runs dispatch h (construct (r.typedConstructor e) args target) final (.ok o) ↔
    ∃ last, Runs dispatch (enter h r (r.typedConstructor e))
      (typedArrayConstructor r (some e) (some (target.getD (r.typedConstructor e))) args)
      last (.ok o) ∧ final = {last with contexts := h.contexts} := by
  rw [typed.construct_iff,wrap,GlobalAudit.restored]
  simp only [BufferConstructors.exposed_ok,enter]

theorem Record.heritage (typed : Record r h e) (caller : Realm) :
    Runs dispatch h (ClassDefinition.superclassParents caller (.object (r.typedConstructor e)))
      h (.ok ⟨some (r.typedProto e),r.typedConstructor e⟩) := by
  obtain ⟨_,found,_,tag,_,enabled,_⟩ := typed.constructor
  have prop := typed.forward
  simp only [own,found,Option.bind_some] at prop
  refine .step (.read found) ?_
  simp only [enabled,ite_true,Program.bind,Bind.bind,pure,Program.done]
  exact Runs.bind_normal ((data_get found tag prop).mpr ⟨rfl,rfl⟩) .done

open ReferenceRecords in
theorem Record.super_call {caller : Realm} {arguments : Arguments} {start : Heap}
    {env : EnvId} {frame : FunctionEnv} {target : ObjectId}
    (installed : Record r start e)
    (scope : EnvironmentRecords.CurrentThis h env (.function frame))
    (nt : frame.newTarget = some target)
    (superclass : method (ecmaDispatch initial opts host policy) frame.functionObject .getProto
      h mid (.ok (some (r.typedConstructor e))))
    (actual : Runs (ecmaDispatch initial opts host policy) mid arguments start (.ok args))
    (action : followed
      (run (ecmaDispatch initial opts host policy) (wrap r (r.typedConstructor e)
        (typedArrayConstructor r (some e) (some target) args)))
      (initializeThis (ecmaDispatch initial opts host policy) caller) start final out) :
    Runs (ecmaDispatch initial opts host policy) h (superCall caller arguments) final out := by
  obtain ⟨c,found,_,_,_,enabled,_⟩ := installed.constructor
  change run _ _ _ _ _
  rw [run_superCall]
  refine .inl ⟨h,.object target,⟨env,frame,scope,rfl,by simp [nt]⟩,?_⟩
  rw [fromTarget]
  refine .inl ⟨mid,.object (r.typedConstructor e),⟨_,_,scope,.inl ⟨_,_,superclass,rfl,rfl⟩⟩,?_⟩
  refine .inl ⟨start,args,actual,.inl ⟨start,true,
    .inl ⟨start,c,⟨_,found,rfl,rfl⟩,rfl,by rw [enabled]⟩,?_⟩⟩
  rcases action with ⟨later,o,made,init⟩|⟨err,raised,eq⟩
  · exact .inl ⟨later,o,Conventions.method_iff.mp
      ((installed.construct_iff (target := some target)).mpr made),init⟩
  · exact .inr ⟨err,Conventions.method_iff.mp
      ((installed.construct_iff (target := some target)).mpr raised),eq⟩

def Sized (cfg : RealmOptions) (args : List Value) (n : Nat) : Prop :=
  match args with
  | [] => n = 0
  | .object _ :: _ => False
  | first :: _ => toIndex cfg first = .done n

theorem Sized.number (cfg : RealmOptions) (small : n < 2^53) (tail : List Value) :
    Sized cfg (.number (Number.ofInt n) :: tail) n :=
  Sharing.Grow.index_number cfg small

theorem Sized.code {nt : ObjectId} (e : Element) (size : Sized r.options args n) :
    typedArrayConstructor r (some e) (some nt) args = allocateTypedArray r e nt n := by
  cases args with
  | nil => change n = 0 at size; subst n; rfl
  | cons v rest =>
    cases v <;> try contradiction
    all_goals
      change toIndex r.options _ = .done n at size
      simp only [typedArrayConstructor,size]
      rfl

/-- All successful public allocations from length or no arguments. The
limit is on the requested byte count after multiplying by the element
size. Prototype identities and both fresh object identities are explicit. -/
theorem Record.sized_iff (typed : Record r h e)
    (buffer : BufferConstructors.Record r h false access) (size : Sized r.options args n) :
    let base := enter h r (r.typedConstructor e)
    Runs dispatch h (construct (r.typedConstructor e) args) final (.ok o) ↔
      h.objects o = none ∧ ∃ b, (staged base r e o).objects b = none ∧
        Limits dispatch (staged base r e o) b r.arrayBufferProto (e.size * n) none ∧
        final = {(finished base r e o b n) with contexts := h.contexts} := by
  intro base
  rw [typed.created_iff]
  simp only [Option.getD_none,size.code,typed.allocate_iff buffer (base := enter h r (r.typedConstructor e)) rfl]
  constructor
  · rintro ⟨_,⟨fresh,b,unused,room,rfl⟩,rfl⟩
    exact ⟨fresh,b,unused,room,rfl⟩
  · rintro ⟨fresh,b,unused,room,rfl⟩
    exact ⟨_,⟨fresh,b,unused,room,rfl⟩,rfl⟩

theorem Record.construct_sized (typed : Record r h e)
    (buffer : BufferConstructors.Record r h false access) (size : Sized r.options args n)
    (fresh : h.objects o = none) (free : h.objects b = none) (ne : o ≠ b)
    (fits : e.size * n < 2^53) :
    Runs (ecmaDispatch r) h (construct (r.typedConstructor e) args)
      (finished h r e o b n) (.ok o) := by
  apply (typed.sized_iff buffer size).mpr
  refine ⟨fresh,b,?_,⟨fits,rfl,by intros; contradiction⟩,rfl⟩
  rw [staged,Heap.get_other _ _ _ _ ne.symm]
  exact free

theorem Record.fault (typed : Record r h e) (fresh : final.objects o = none)
    (run : Runs dispatch (enter h r (r.typedConstructor e))
      (typedArrayConstructor r (some e) (some (target.getD (r.typedConstructor e))) args)
        final (.error (.fault err))) :
    Runs dispatch h (construct (r.typedConstructor e) args target)
      {(final.set o (errorCell (r.errorProto (.native err)))) with contexts := h.contexts}
      (.error (.thrown (.object o))) :=
  typed.construct_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_fault r fresh))

/-- The element count can be a valid index and the byte allocation still
be too large. In this case the public constructor throws RangeError. -/
theorem Record.refused {id : ObjectId} (typed : Record r h e)
    (buffer : BufferConstructors.Record r h false access) (size : Sized r.options args n)
    (fresh : h.objects o = none) (free : h.objects b = none) (ne : o ≠ b) :
    let base := enter h r (r.typedConstructor e)
    let started := staged base r e o
    let refused := started.set b (BufferConstructors.blank r.arrayBufferProto false none)
    ¬(e.size * n < 2^53 ∧ host.canAllocate refused (e.size * n) false = true) →
    refused.objects id = none →
    Runs dispatch h (construct (r.typedConstructor e) args)
      {(refused.set id (errorCell (r.errorProto (.native .rangeError)))) with contexts := h.contexts}
      (.error (.thrown (.object id))) := by
  intro base started refused denied unused
  apply typed.fault (final := refused) (err := .rangeError) unused
  rw [size.code]
  have beginRun : Runs dispatch base (beginTypedArray r e (r.typedConstructor e))
      started (.ok ⟨o,e⟩) :=
    (begin_iff (withoutLength := false)).mpr ⟨_,_,(typed.proto (base := base) rfl).mpr ⟨rfl,rfl⟩,fresh,rfl,rfl⟩
  have get := (proto_buffer (initial := initial) (opts := opts) (host := host) (policy := policy)
    buffer (untouched (e := e) (base := base) buffer rfl fresh)).mpr ⟨rfl,rfl⟩
  have blank : started.objects b = none := by
    unfold started
    rw [staged,Heap.get_other _ _ _ _ ne.symm]
    exact free
  have fail := BufferConstructors.local_refused (n := e.size*n) (limit := none)
    get blank (by intros; contradiction) denied
  exact Runs.bind_normal beginRun (Runs.bind_abrupt (Runs.bind_abrupt fail))

end Ecma262.Runtime.TypedConstructors
