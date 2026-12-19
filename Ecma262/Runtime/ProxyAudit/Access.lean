module

public import Ecma262.Runtime.ProxyAudit.Installation
public import Ecma262.Runtime.TemplateAudit.Operations
public import Ecma262.Runtime.BufferConstructors.Creation
public import Ecma262.CollectionKeys.Combine

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open StandardObjects WeakConstructors
open TemplateAudit (Exact)
open CollectionConstructors (proxyCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r initial : Realm} {h final : Heap} {δ : Dispatch} {c : Cell} {f o t u : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {args : List Value} {nt : Option ObjectId} {v : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem exact_bind {p : Program α} {k : α → Program β} {mid : Heap} {a : α}
    (step : Exact δ h p mid a) :
    Runs δ h (Program.bind p k) final out ↔ Runs δ mid (k a) final out := by
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,first,tail⟩
    obtain ⟨rfl,rfl⟩ := (step _ _).mp first
    exact tail
  · exact fun last => ⟨_,_,step.run,last⟩

theorem exact_data {k : Key} {v : Value} {w e b : Bool} (found : h.objects o = some c)
    (route : (dispatch).body h.contexts o c (.own k) = ordinaryBody o c (.own k) ∧
      ∀ recv, (dispatch).body h.contexts o c (.get k recv) = some (ordinaryGet o k recv))
    (prop : c.base.own k = some ⟨.data v w,e,b⟩) (recv : Value) :
    Exact dispatch h (invoke o (.get k recv)) h v := by
  have seen : Exact dispatch h (invoke o (.own k)) h (some ⟨.data v w,e,b⟩) := by
    intro last out
    rw [StringInstances.invoke_iff found (p := .done (some ⟨.data v w,e,b⟩)) (by
      rw [route.1,ordinaryBody,prop])]
    exact ArrayInstances.done_iff
  intro last out
  rw [StringInstances.invoke_iff found (p := ordinaryGet o k recv)
    (route.2 recv)]
  simp only [ordinaryGet,Bind.bind,exact_bind seen]
  exact ArrayInstances.done_iff

theorem Installed.lookup (installed : Installed r h)
    (member : own h r.proxyConstructor (key "revocable") = some (Attributes.data {} (.object f))) :
    Exact dispatch h (get r.proxyConstructor (key "revocable")) h (.object f) := by
  obtain ⟨c,found,_,tag,_⟩ := installed.ctor.live
  simp only [own,found,Option.bind_some,Attributes.data] at member
  apply exact_data found _ member
  simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]

theorem Installed.public_iff (installed : Installed r h)
    (member : own h r.proxyConstructor (key "revocable") = some (Attributes.data {} (.object f))) :
    Runs dispatch h (invokeValue r (.object r.proxyConstructor) (key "revocable") args) final out ↔
    Runs dispatch h (wrap r f (proxyRevocable r (argument args 0) (argument args 1))) final out := by
  obtain ⟨fn,see,entry⟩ := installed.revocable
  have eq : fn = f := by simpa [Attributes.data] using see.symm.trans member
  subst fn
  change Runs _ _ (Program.bind (get r.proxyConstructor (key "revocable"))
    (fun v => call v (.object r.proxyConstructor) args)) _ _ ↔ _
  rw [exact_bind (installed.lookup member),entry.call_iff]
  rfl

theorem Installed.construct_iff (installed : Installed r h) :
    Runs dispatch h (construct r.proxyConstructor args nt) final (.ok o) ↔
    ∃ t u c, argument args 0 = .object t ∧ argument args 1 = .object u ∧
      h.objects t = some c ∧ h.objects o = none ∧ final = h.set o (proxyCell t u c) := by
  refine Iff.trans installed.live.construct ?_
  rw [CollectionConstructors.boundary,GlobalAudit.restored]
  simp only [BufferConstructors.exposed_ok,CollectionConstructors.result,
    CollectionConstructors.proxy_create]
  constructor
  · rintro ⟨_,⟨_,_,_,a,b,found,fresh,rfl⟩,rfl⟩
    exact ⟨_,_,_,a,b,found,fresh,rfl⟩
  · rintro ⟨_,_,_,a,b,found,fresh,rfl⟩
    exact ⟨_,⟨_,_,_,a,b,found,fresh,rfl⟩,rfl⟩

def bad (args : List Value) :=
  (argument args 0).kind ≠ .object ∨ (argument args 1).kind ≠ .object

theorem rejects {x y : Value} (invalid : x.kind ≠ .object ∨ y.kind ≠ .object) :
    proxyCreate x y = .raise .typeError := by
  cases x <;> cases y <;> first | rfl | simp [Value.kind] at invalid

theorem Installed.reject_construct (installed : Installed r h)
    (fresh : h.objects o = none) (invalid : bad args) (nt : Option ObjectId) :
    Runs dispatch h (construct r.proxyConstructor args nt)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply installed.live.construct.mpr
  rw [CollectionConstructors.result,rejects invalid]
  exact withContext_restores _ h ((enter h r r.proxyConstructor).set o
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh)

theorem Installed.reject_revocable (installed : Installed r h)
    (fresh : h.objects o = none) (invalid : bad args) :
    Runs dispatch h (invokeValue r (.object r.proxyConstructor) (key "revocable") args)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  obtain ⟨f,member,_⟩ := installed.revocable
  apply (installed.public_iff member).mpr
  rw [proxyRevocable,rejects invalid]
  exact withContext_restores _ h ((enter h r f).set o
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done fresh)

end Ecma262.Runtime.ProxyAudit
