module

public import Ecma262.Runtime.ObjectPrototype.Public
public import Ecma262.Runtime.ProxyAudit.Reentrant

@[expose] public section

namespace Ecma262.Runtime.ObjectPrototype
open ReferenceRecords OperatorsAudit ObjectPublic
open WeakConstructors (enter)
open ProxyAudit (revoker cleared first_call exact_data exact_bind)
open TemplateAudit (Exact)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy}
    {h m f : Heap} {c obj fn : Cell} {o p t u g : ObjectId}
    {v recv : Value} {k : Key} {w e b : Bool} {setter : Accessor} {err : Abrupt}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- A concrete conversion-path lemma. A successful lookup of the
exotic method is followed by its current callability test and a call
with the string hint. Any abrupt result bypasses object coercion. -/
theorem exotic (get : method δ o (.get (.sym r.options.toPrimitiveSymbol) (.object o))
    h m (.ok (.object g))) (found : m.objects g = some fn) (callable : fn.callable = true)
    (called : method δ g (.call (.object o) [.string Hint.string.text]) m f out)
    (result : out = .ok .undefined ∨ ∃ err, out = .error err) :
    coercion δ (toPropertyKey r.options (.object o)) h f
      (match out with
       | .ok _ => .ok (key "undefined")
       | .error err => .error err) := by
  simp only [toPropertyKey,toPrimitive,Bind.bind,Eval.bind,coercion,followed]
  refine .inl ⟨m,.object g,get,?_⟩
  simp only [Eval.bind,coercion,followed]
  refine .inl ⟨m,fn,⟨_,found,rfl,rfl⟩,?_⟩
  simp only [callable,Bool.not_true,Bool.false_eq_true,ite_false,Eval.bind,coercion,followed]
  rcases result with rfl|⟨err,rfl⟩
  · exact .inl ⟨f,.undefined,called,⟨rfl,rfl⟩⟩
  · exact .inr ⟨_,called,rfl⟩

/-- The key's @@toPrimitive is a real revoker. It returns undefined,
yielding the key "undefined", after clearing both proxy slots. -/
theorem revoke_key
    (found : h.objects o = some c) (ordinary : c.flavor = .ordinary) (untyped : c.typedArray = none)
    (own : c.base.own (.sym r.options.toPrimitiveSymbol) = some ⟨.data (.object g) w,e,b⟩)
    (live : h.objects g = some (revoker r p)) (proxy : h.objects p = some obj) (ne : g ≠ p) :
    coercion dispatch (toPropertyKey r.options (.object o)) h
      (cleared h g p (revoker r p) obj) (.ok (key "undefined")) := by
  have read : Exact dispatch h
      (invoke o (.get (.sym r.options.toPrimitiveSymbol) (.object o))) h (.object g) :=
    exact_data found (by simp [ecmaDispatch,runtimeDispatch,ordinary,untyped,
      objectDispatch,ordinaryBody]) own _
  have invokeMethod : method dispatch g (.call (.object o) [.string Hint.string.text])
      h (cleared h g p (revoker r p) obj) (.ok .undefined) := by
    have fired := (first_call (initial := initial) (opts := opts) (host := host)
      (policy := policy) live rfl (r := r) rfl rfl proxy ne
      (.object o) [.string Hint.string.text]).run
    change Runs _ _ (Program.bind (Runtime.read g) (fun c => if c.callable then invoke g (.call (.object o) [.string Hint.string.text]) else .raise .typeError)) _ _ at fired
    rw [CollectionKeys.Methods.read_at live] at fired
    exact Conventions.method_iff.mp fired
  exact exotic (r := r) (Conventions.method_iff.mp read.run) live rfl invokeMethod (.inl rfl)


def op (test : Bool) : ObjectProtoMethod :=
  if test then .propertyIsEnumerable else .hasOwnProperty

theorem public_probe (ins : Installed r h) (test : Bool) (recv : Value) (args : List Value) :
    Responds dispatch r h (op test) recv args
      (probe dispatch r recv (argument args 0) test) := by
  cases test
  · exact hasOwn ins _ _
  · exact enumerable ins _ _

/-- A public call can revoke the very proxy it is about to inspect.
Both a nullish receiver and this now-revoked receiver yield a TypeError,
but only after the key's observable effects in the method's realm. -/
theorem revoking_probe
    (ins : Installed r h) (found : h.objects o = some c)
    (ordinary : c.flavor = .ordinary) (untyped : c.typedArray = none)
    (own : c.base.own (.sym r.options.toPrimitiveSymbol) = some ⟨.data (.object g) w,e,b⟩)
    (live : h.objects g = some (revoker r p)) (proxy : h.objects p = some obj)
    (clean : obj.typedArray = none) (ne : g ≠ p)
    (receiver : (recv = .null ∨ recv = .undefined) ∨ recv = .object p)
    (test : Bool) (fresh : h.objects errorId = none) :
    let after := cleared h g p (revoker r p) obj
    Runs dispatch h (publicCall r (.proto (op test)) recv [.object o])
      (after.set errorId (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object errorId))) := by
  intro after
  obtain ⟨fn,_,bridge⟩ := public_probe (initial := initial) (opts := opts)
    (host := host) (policy := policy) ins test recv [.object o]
  let begin := enter h r fn
  let mid := cleared begin g p (revoker r p) obj
  have keyDone : coercion dispatch (toPropertyKey r.options (.object o))
      begin mid (.ok (key "undefined")) :=
    revoke_key found ordinary untyped own live proxy ne
  have failure : probe dispatch r recv (.object o) test begin mid
      (.error (.fault .typeError)) := by
    rcases receiver with bad | rfl
    · exact (nullish bad).mpr (.inl ⟨_,keyDone,rfl⟩)
    apply probe_error.mpr
    refine .inr ⟨_,_,keyDone,.inr ⟨mid,p,⟨rfl,rfl⟩,?_⟩⟩
    rw [←run_invoke,run]
    exact (ProxyAudit.post_iff (h := mid) (p := p) (c := {obj with flavor := .proxy none})
      (Heap.get_set ..) rfl clean _ rfl).mpr ⟨rfl,rfl⟩
  have free : mid.objects errorId = none := by
    have ng : errorId ≠ g := by rintro rfl; rw [live] at fresh; contradiction
    have np : errorId ≠ p := by rintro rfl; rw [proxy] at fresh; contradiction
    exact (Heap.get_other _ _ _ _ np).trans ((Heap.get_other _ _ _ _ ng).trans fresh)
  exact (bridge _ _).mpr ⟨mid,_,.fault .typeError,failure,⟨errorId,free,rfl,rfl⟩,rfl⟩

/-- The tag accessor executes a revocation. Its non-string result is
ignored. The original receiver's fallback and the modified heap survive. -/
theorem revoking_tag
    (found : h.objects o = some c) (ordinary : c.flavor = .ordinary) (untyped : c.typedArray = none)
    (own : c.base.own (.sym r.tagSymbol) = some ⟨.accessor (some g) setter,e,b⟩)
    (live : h.objects g = some (revoker r p)) (proxy : h.objects p = some obj) (ne : g ≠ p) :
    Runs dispatch h (ObjectProto.stringify r (.object o)) f out ↔
      render (fallback c false) (cleared h g p (revoker r p) obj) f out := by
  have arr : ∀ m result, method dispatch o .isArray h m result ↔
      m = h ∧ result = .ok false := by
    intro m result
    rw [←run_invoke,run,StringInstances.invoke_iff found (p := .done false) (by
      simp [ecmaDispatch,runtimeDispatch,ordinary,untyped,objectDispatch,ordinaryBody])]
    exact ArrayInstances.done_iff
  have get : Exact dispatch h (Runtime.get o (.sym r.tagSymbol))
      (cleared h g p (revoker r p) obj) .undefined := by
    intro m result
    rw [Runtime.get,StringInstances.invoke_iff found
      (p := ordinaryGet o (.sym r.tagSymbol) (.object o)) (by
        simp [ecmaDispatch,runtimeDispatch,ordinary,untyped,objectDispatch,ordinaryBody])]
    simp only [ordinaryGet,Bind.bind,exact_bind (ProxyAudit.plain_property found ordinary
      untyped _),own]
    exact first_call live rfl (r := r) rfl rfl proxy ne _ _ _ _
  rw [object_display,after_array arr found]
  change followed _ _ _ _ _ ↔ _
  simp only [followed,← run_invoke,run,show ∀ f out,
    Runs dispatch h (invoke o (.get (.sym r.tagSymbol) (.object o))) f out ↔
      f = cleared h g p (revoker r p) obj ∧ out = .ok .undefined from get]
  grind [choose]

end Ecma262.Runtime.ObjectPrototype
