module

public import Ecma262.Runtime.WeakConstructors.Registration

@[expose] public section

namespace Ecma262.Runtime.WeakConstructors
open StandardObjects HostLayer.Fields

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {includeRef : Bool}
  {name : JSString} {arity : Nat} {op : WeakMethod} {o fn : ObjectId} {c : Cell}
  {args : List Value} {target held token recv v : Value}

theorem invoked (entry : Entry r h o (.weak op) name arity false)
    (run : Runs (ecmaDispatch initial opts host policy) (enter h r o)
      (weakMethod r op recv args) final (.ok v)) :
    Runs (ecmaDispatch initial opts host policy) h (call (.object o) recv args)
      {final with contexts := h.contexts} (.ok v) :=
  (method_call entry).mpr (withContext_restores _ _ _ _ _ _ (run.expose_normal r))

theorem ref_new (installed : Record r h .ref includeRef)
    (ok : Identity.language h target = true) (free : h.objects o = none) :
    Runs (ecmaDispatch initial opts host policy) h
      (construct (r.weakConstructor .ref) [target])
      (refHeap h o (r.weakProto .ref) target) (.ok o) := by
  let start := enter h r (r.weakConstructor .ref)
  apply installed.constructed (nt := none) (args := [target])
    (final := refHeap start o (r.weakProto .ref) target)
  apply (ref_iff (target := target) (h := enter h r (r.weakConstructor .ref))).mpr
  rw [ite_eq_left (show Identity.language start target = true from ok)]
  exact .inl ⟨start,_,o,installed.direct,free,rfl,rfl⟩

theorem ref_invalid (installed : Record r h .ref includeRef)
    (invalid : Identity.language h target = false) (free : h.objects o = none) :
    Runs (ecmaDispatch initial opts host policy) h
      (construct (r.weakConstructor .ref) [target])
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply installed.reject_new (nt := none) (args := [target]) free
  apply (ref_iff (target := target) (h := enter h r (r.weakConstructor .ref))).mpr
  rw [ite_eq_right (Bool.eq_false_iff.mp
    (show Identity.language (enter h r (r.weakConstructor .ref)) target = false from invalid))]
  exact ⟨rfl,rfl⟩

/-- The ordinary lookup at a fresh instance reaches the actual installed
descriptor. Only the prototype's heap cell needs to survive the allocation. -/
theorem Record.inherited {k : Family} (installed : Record r h k includeRef)
    (live : final.objects o = some c) (fresh : Instances.FreshOrdinary c (k.proto r))
    (typed : c.typedArray = none) (same : final.objects (k.proto r) = h.objects (k.proto r))
    {key : Key} {w e b : Bool} (data : own h (k.proto r) key = some ⟨.data v w,e,b⟩) :
    Runs (ecmaDispatch initial opts host policy) final (get o key) final (.ok v) := by
  obtain ⟨pc,seen,flavor,untyped,_⟩ := installed.ordinary
  obtain ⟨ordinary,proto,_,empty,_⟩ := fresh
  simp only [own,seen,Option.bind_some] at data
  refine .step (.invoke live (body := ordinaryGet o key (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,typed,ordinaryBody]
  refine .step (.invoke live (body := .done none) ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,typed,ordinaryBody,empty]
  refine .step (.invoke live (body := .done (some (k.proto r))) ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,typed,ordinaryBody,proto]
  refine .step (.invoke (same.trans seen) (body := ordinaryGet (k.proto r) key (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,untyped,ordinaryBody]
  refine .step (.invoke (same.trans seen) (body := .done (some ⟨.data v w,e,b⟩)) ?_ .done) .done
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,untyped,ordinaryBody,data]

theorem Record.proto_ne {k : Family} (installed : Record r h k includeRef)
    (free : h.objects o = none) : k.proto r ≠ o := by
  obtain ⟨pc,seen,_⟩ := installed.ordinary
  rintro rfl
  rw [free] at seen
  contradiction

theorem ref_and_deref (installed : Record r h .ref includeRef)
    (ok : Identity.language h target = true) (free : h.objects o = none) :
    let after := refHeap h o (r.weakProto .ref) target
    let δ := ecmaDispatch initial opts host policy
    Runs δ h (construct (r.weakConstructor .ref) [target]) after (.ok o) ∧
      ∃ method, own h (r.weakProto .ref) (key "deref") =
        some (Attributes.data {} (.object method)) ∧
        Runs δ after (get o (key "deref")) after (.ok (.object method)) ∧
        Runs δ after (call (.object method) (.object o) []) (keep after target) (.ok target) := by
  intro after δ
  have deref : MethodAt r h .ref (lit "deref") 0 .deref :=
    installed.methods (lit "deref",0,.deref) (.head _)
  obtain ⟨method,link,entry⟩ := deref.linked
  refine ⟨ref_new installed ok free,method,link,?_,?_⟩
  · have apart := installed.proto_ne free
    obtain ⟨live,fresh,_⟩ := ref_shape h o (r.weakProto .ref) target
    exact installed.inherited live fresh rfl
      ((Heap.get_other _ _ _ _ apart).trans (Heap.get_other _ _ _ _ apart)) link
  have ne := entry.fresh_ne free
  have same : after.objects method = h.objects method :=
    (Heap.get_other _ _ _ _ ne).trans (Heap.get_other _ _ _ _ ne)
  let start := enter after r method
  apply invoked (entry.after same) (recv := .object o) (args := []) (final := keep start target)
  apply (deref_iff (show start.objects o = some (refCell (r.weakProto .ref) target) from
    Heap.get_set ..)).mpr
  exact ⟨rfl,rfl⟩

theorem registry_new (installed : Record r h .registry includeRef)
    (found : h.objects fn = some c) (callable : c.callable = true) (free : h.objects o = none)
    (standard : r.browser = false ∨ host.makeJobCallback fn = .done none) :
    Runs (ecmaDispatch initial opts host policy) h
      (construct (r.weakConstructor .registry) [.object fn])
      (registryHeap h o r (r.weakProto .registry) ⟨fn,none⟩) (.ok o) := by
  let start := enter h r (r.weakConstructor .registry)
  let p := r.weakProto .registry
  let allocated := start.set o (registryBeforeCapture r p)
  apply installed.constructed (nt := none) (args := [.object fn])
    (final := registryHeap start o r p ⟨fn,none⟩)
  apply (registry_iff (show start.objects fn = some c from found)).mpr
  rw [ite_eq_left callable]
  refine .inl ⟨start,p,o,allocated,none,registryBeforeCapture r p,installed.direct,
    free,?_,Heap.get_set ..,rfl,rfl⟩
  unfold Captured
  split
  · rcases standard with off|normal
    · rename_i on; rw [off] at on; contradiction
    · change Runs _ _ (host.makeJobCallback fn) _ _
      rw [normal]; exact .done
  · exact ⟨rfl,rfl⟩

theorem registry_invalid (installed : Record r h .registry includeRef)
    (invalid : ∀ id, target = .object id → ∃ cell, h.objects id = some cell ∧ cell.callable = false)
    (free : h.objects o = none) :
    Runs (ecmaDispatch initial opts host policy) h
      (construct (r.weakConstructor .registry) [target])
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply installed.reject_new (nt := none) (args := [target]) free
  by_cases obj : ∃ id, target = .object id
  · obtain ⟨id,rfl⟩ := obj
    obtain ⟨d,found,bad⟩ := invalid id rfl
    apply (registry_iff (show (enter h r (r.weakConstructor .registry)).objects id = some d from
      found)).mpr
    rw [ite_eq_right (Bool.eq_false_iff.mp bad)]
    exact ⟨rfl,rfl⟩
  · change Runs _ _ (finalizationRegistryConstructor r (some (r.weakConstructor .registry)) target) _ _
    rw [registry_primitive (not_exists.mp obj)]
    exact .done

theorem registry_and_register (installed : Record r h .registry includeRef)
    (found : h.objects fn = some c) (callable : c.callable = true) (free : h.objects o = none)
    (standard : r.browser = false ∨ host.makeJobCallback fn = .done none)
    (ok : allowed h target held token = true) :
    let p := r.weakProto .registry
    let cb : JobCallback := ⟨fn,none⟩
    let after := registryHeap h o r p cb
    let δ := ecmaDispatch initial opts host policy
    Runs δ h (construct (r.weakConstructor .registry) [.object fn]) after (.ok o) ∧
      ∃ method, own h p (key "register") = some (Attributes.data {} (.object method)) ∧
        Runs δ after (get o (key "register")) after (.ok (.object method)) ∧
        Runs δ after (call (.object method) (.object o) [target,held,token])
          (append after o (registryCell r p cb) ⟨cb,[]⟩ (registration target held token))
          (.ok .undefined) := by
  intro p cb after δ
  have reg : MethodAt r h .registry (lit "register") 2 .register :=
    installed.methods (lit "register",2,.register) (.head _)
  obtain ⟨method,link,entry⟩ := reg.linked
  refine ⟨registry_new installed found callable free standard,method,link,?_,?_⟩
  · have apart := installed.proto_ne free
    obtain ⟨_,_,live,fresh,_⟩ := registry_shape h o r p cb
    exact installed.inherited live fresh rfl
      ((Heap.get_other _ _ _ _ apart).trans (Heap.get_other _ _ _ _ apart)) link
  have ne := entry.fresh_ne free
  have same : after.objects method = h.objects method :=
    (Heap.get_other _ _ _ _ ne).trans (Heap.get_other _ _ _ _ ne)
  let start := enter after r method
  apply invoked (entry.after same) (recv := .object o) (args := [target,held,token])
    (final := append start o (registryCell r p cb) ⟨cb,[]⟩ (registration target held token))
  apply (register_iff (target := target) (held := held) (token := token)
    (show start.objects o = some (registryCell r p cb) from Heap.get_set ..)
    (slots := ⟨cb,[]⟩) rfl).mpr
  rw [ite_eq_left (show allowed start target held token = true from ok)]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.WeakConstructors
