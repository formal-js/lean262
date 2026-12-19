module

public import Ecma262.Runtime.ProxyAudit.Create
public import Ecma262.Runtime.ReferenceRecords.Private

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open WeakConstructors Invariants
open TemplateAudit (Exact)
open CollectionConstructors (proxyCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def cleared (h : Heap) (f p : ObjectId) (fn obj : Cell) : Heap :=
  (h.set f {fn with flavor := .revoker none}).set p {obj with flavor := .proxy none}

variable {r initial : Realm} {h final : Heap} {δ : Dispatch} {c obj fn : Cell}
    {f o t u p : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {args : List Value} {recv : Value} {slot : Option ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem write_exact (found : h.objects o = some c) (cell : Cell) :
    Exact δ h (write o cell) (h.set o cell) () := by
  intro last out
  change ReferenceRecords.run δ _ _ _ _ ↔ _
  rw [ReferenceRecords.run_write]
  exact and_iff_right ⟨_,found⟩

theorem revoker_call (found : h.objects f = some fn) (tag : fn.flavor = .revoker slot)
    (owner : fn.realm = some r) (callable : fn.callable = true) :
    Runs dispatch h (call (.object f) recv args) final out ↔
    ∃ last, Runs dispatch (enter h r f) (revoke f fn slot) last out ∧
      final = {last with contexts := h.contexts} := by
  change Runs _ _ (Program.bind (read _) fun c =>
    if c.callable then invoke f (.call recv args) else .raise .typeError) _ _ ↔ _
  rw [CollectionKeys.Methods.read_at found,callable,ite_eq_left rfl,
    StringInstances.invoke_iff found (p := withContext (active r f) (revoke f fn slot)) (by
      simp [ecmaDispatch,runtimeDispatch,tag,revokerMethod,owner,active]),GlobalAudit.restored]
  rfl

theorem clear_exact (found : h.objects f = some fn) (present : h.objects p = some obj)
    (ne : f ≠ p) :
    Exact δ h (revoke f fn (some p)) (cleared h f p fn obj) .undefined := by
  have seen : (h.set f {fn with flavor := .revoker none}).objects p = some obj := by
    rw [Heap.get_other _ _ _ _ ne.symm,present]
  intro last out
  simp only [revoke,Bind.bind,exact_bind (write_exact found _),
    CollectionKeys.Methods.read_at seen,exact_bind (write_exact seen _)]
  exact ArrayInstances.done_iff

/-- Arbitrary own properties on either object survive. The dispatched
call enters the function's realm, nulls the revoker before clearing both
proxy slots, and restores the caller's contexts. -/
theorem first_call (found : h.objects f = some fn) (tag : fn.flavor = .revoker (some p))
    (owner : fn.realm = some r) (callable : fn.callable = true)
    (present : h.objects p = some obj) (ne : f ≠ p) (recv : Value) (args : List Value) :
    Exact dispatch h (call (.object f) recv args) (cleared h f p fn obj) .undefined := by
  intro last out
  rw [revoker_call found tag owner callable]
  have step := clear_exact (h := enter h r f) (δ := dispatch) found present ne
  constructor
  · rintro ⟨_,run,rfl⟩
    obtain ⟨rfl,rfl⟩ := (step _ _).mp run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,step.run,rfl⟩

theorem repeated (found : h.objects f = some fn) (tag : fn.flavor = .revoker none)
    (owner : fn.realm = some r) (callable : fn.callable = true) (recv : Value) (args : List Value) :
    Exact dispatch h (call (.object f) recv args) h .undefined := by
  intro last out
  rw [revoker_call found tag owner callable]
  constructor
  · rintro ⟨_,run,rfl⟩
    cases run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,.done,rfl⟩

theorem after_clear (h : Heap) (fn obj : Cell) (ne : f ≠ p)
    (tag : obj.flavor = .proxy (some (t,u))) :
    let last := cleared h f p fn obj
    last.objects p = some {obj with flavor := .proxy none} ∧
    last.objects f = some {fn with flavor := .revoker none} ∧
    proxyTransition True obj {obj with flavor := .proxy none} ∧
    ∀ id, id ≠ f → id ≠ p → last.objects id = h.objects id := by
  refine ⟨Heap.get_set ..,?_,⟨_,tag,rfl,rfl,.inr ⟨trivial,rfl⟩⟩,?_⟩
  · rw [cleared,Heap.get_other _ _ _ _ ne,Heap.get_set]
  · intro id nf np
    rw [cleared,Heap.get_other _ _ _ _ np,Heap.get_other _ _ _ _ nf]

theorem post_iff (live : h.objects p = some c) (tag : c.flavor = .proxy none)
    (bare : c.typedArray = none) (m : Method α) (essential : Invariants.essential m = true) :
    Runs dispatch h (invoke p m) final out ↔
      final = h ∧ out = .error (.fault .typeError) := by
  rw [StringInstances.invoke_iff live (p := .raise .typeError) (by
    simp only [ecmaDispatch,runtimeDispatch,tag,bare,Option.isSome_none,Bool.false_eq_true,
      ite_false,objectDispatch]
    cases m <;> first | rfl | contradiction)]
  exact ArrayInstances.done_iff

theorem post_throw (live : h.objects p = some c) (tag : c.flavor = .proxy none)
    (bare : c.typedArray = none) (m : Method α) (supported : hasMethod c m = true)
    (caller : Realm) (fresh : h.objects o = none) :
    Runs dispatch h (exposeThrow caller (invoke p m))
      (h.set o (errorCell (caller.errorProto (.native .typeError))))
      (.error (.thrown (.object o))) := by
  have test : essential m = true := by cases m <;> first | rfl | contradiction
  exact Runs.expose_fault caller (kind := .typeError)
    ((post_iff live tag bare m test).mpr ⟨rfl,rfl⟩) fresh

theorem post_array (live : h.objects p = some c) (tag : c.flavor = .proxy none)
    (bare : c.typedArray = none) :
    Runs dispatch h (isArray (.object p)) final out ↔
      final = h ∧ out = .error (.fault .typeError) := by
  rw [isArray,StringInstances.invoke_iff live (p := .raise .typeError) (by
    simp only [ecmaDispatch,runtimeDispatch,tag,bare,Option.isSome_none,Bool.false_eq_true,
      ite_false,objectDispatch]
    rfl)]
  exact ArrayInstances.done_iff

theorem post_realm (live : h.objects p = some c) (tag : c.flavor = .proxy none)
    (bare : c.realm = none) (r : Realm) :
    Runs δ h (getFunctionRealm r p) h (.error (.fault .typeError)) := by
  apply Conventions.repeat_iff.mpr
  apply Repeats.abrupt
  simp only [Bind.bind,CollectionKeys.Methods.read_at live,tag,bare]
  exact .done

end Ecma262.Runtime.ProxyAudit
