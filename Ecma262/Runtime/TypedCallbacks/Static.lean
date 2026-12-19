module

public import Ecma262.Runtime.TypedCallbacks.Sources

@[expose] public section

namespace Ecma262.Runtime.TypedCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items cb thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open TypedConstructors (Record Abstract)
open StandardObjects
open WeakConstructors (Entry enter wrap)
open TemplateAudit (Exact)
open Buffer (Element)

inductive Static
  | fromSource | ofItems
  deriving DecidableEq

def Static.label : Static → JSString
  | .fromSource => lit "from"
  | .ofItems => lit "of"

def Static.arity : Static → Nat
  | .fromSource => 1
  | .ofItems => 0

def Static.code : Static → TypedMethod
  | .fromSource => .fromSource
  | .ofItems => .ofItems

def Static.effect (δ : Dispatch) (r : Realm) (recv : Value) (args : List Value) : Static → Effect Value
  | .fromSource => TypedCallbacks.fromSource δ r recv (argument args 0) (argument args 1) (argument args 2)
  | .ofItems => TypedCallbacks.ofItems δ r recv args

def Static.Link (r : Realm) (h : Heap) (op : Static) (fn : ObjectId) :=
  own h r.typedArrayConstructor (.str op.label) = some (Attributes.data {} (.object fn)) ∧
  Entry r h fn (.typedMethod op.code) op.label op.arity false

def staticCall (base : ObjectId) (op : Static) (recv : Value) (args : List Value) : Program Value := do
  call (← get base (.str op.label)) recv args

/-- Own methods on a concrete constructor would shadow the common methods.
Check the absence of both keys independently of the prototype link. -/
def unshadowed (r : Realm) (h : Heap) : Bool :=
  Element.all.all fun e =>
    (own h (r.typedConstructor e) (key "from")).isNone &&
    (own h (r.typedConstructor e) (key "of")).isNone

variable {op : Static} {e : Element} {base : ObjectId}
local notation "dispatch" => ecmaDispatch caller opts host policy

theorem unshadowed_at (pass : unshadowed r h = true) (e : Element) (op : Static) :
    own h (r.typedConstructor e) (.str op.label) = none := by
  have clean := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pass e (TypedConstructors.listed e))
  cases op
  · exact Option.isNone_iff_eq_none.mp clean.1
  · exact Option.isNone_iff_eq_none.mp clean.2

theorem Static.link (ins : Abstract r h) (op : Static) :
    ∃ fn, Link r h op fn := by
  obtain ⟨fn,desc,entry⟩ := ins.staticMethods (op.label,op.arity,op.code) (by cases op <;> decide +kernel)
  exact ⟨fn,desc,entry⟩

theorem Static.lookup (ins : Abstract r h) (link : Link r h op fn) (v : Value) :
    Exact dispatch h (invoke r.typedArrayConstructor (.get (.str op.label) v)) h (.object fn) := by
  obtain ⟨c,live,_,tag,_⟩ := ins.ctor.live
  have desc := link.1
  simp only [own,live,Option.bind_some,Attributes.data] at desc
  apply ProxyAudit.exact_data live _ desc
  simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]

theorem Static.inherit (ins : Abstract r h) (link : Link r h op fn)
    (installed : Record r h e) (pass : unshadowed r h = true) :
    Exact dispatch h (get (r.typedConstructor e) (.str op.label)) h (.object fn) := by
  obtain ⟨c,live,_,tag,_,_,parent,_⟩ := installed.constructor
  have absent := unshadowed_at pass e op
  simp only [own,live,Option.bind_some] at absent
  let obj := r.typedConstructor e
  let k := Key.str op.label
  have missing : Exact dispatch h (invoke obj (.own k)) h none := by
    intro last out
    rw [StringInstances.invoke_iff live (p := .done none) (by
      simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,k,absent])]
    exact ArrayInstances.done_iff
  have proto : Exact dispatch h (invoke obj .getProto) h (some r.typedArrayConstructor) := by
    intro last out
    rw [StringInstances.invoke_iff live (p := .done (some r.typedArrayConstructor)) (by
      simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,parent])]
    exact ArrayInstances.done_iff
  intro last out
  rw [get,StringInstances.invoke_iff live (p := ordinaryGet obj k (.object obj)) (by
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,obj,k])]
  simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind missing,ProxyAudit.exact_bind proto]
  exact lookup ins link _ _ _

theorem Static.algorithm :
    run δ (typedMethod r op.code recv args) = effect δ r recv args op := by
  cases op
  · exact run_fromSource
  · exact run_of

theorem Static.observed (link : Link r h op fn)
    (lookup : Exact dispatch h (get base (.str op.label)) h (.object fn)) :
    Runs dispatch h (staticCall base op recv args) final out ↔
      ArrayPublic.observe r fn (effect dispatch r recv args op) h final out := by
  change Runs _ _ (Program.bind (get base (.str op.label)) (fun v => call v recv args)) _ _ ↔ _
  have body : run dispatch (builtinCall r fn (.typedMethod op.code) recv args opts) =
      effect dispatch r recv args op := algorithm
  rw [ProxyAudit.exact_bind lookup,link.2.call_iff,wrap,GlobalAudit.restored,← body]
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,enter,run]
  | error e =>
    simp only [CollectionAbrupt.expose_error,ArrayPublic.observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem Static.installed (ins : Abstract r h) (op : Static) (recv : Value) (args : List Value) :
    ∃ fn, Link r h op fn ∧
      ∀ final out, Runs dispatch h (staticCall r.typedArrayConstructor op recv args) final out ↔
        ArrayPublic.observe r fn (effect dispatch r recv args op) h final out := by
  obtain ⟨fn,entry⟩ := link ins op
  exact ⟨fn,entry,fun _ _ => observed entry (lookup ins entry _)⟩

theorem Static.inherited (ins : Abstract r h) (sub : Record r h e) (pass : unshadowed r h = true)
    (op : Static) (args : List Value) :
    let base := r.typedConstructor e
    ∃ fn, Link r h op fn ∧
      ∀ final out, Runs dispatch h (staticCall base op (.object base) args) final out ↔
        ArrayPublic.observe r fn (effect dispatch r (.object base) args op) h final out := by
  obtain ⟨fn,entry⟩ := link ins op
  exact ⟨fn,entry,fun _ _ => observed entry (inherit ins entry sub pass)⟩

end Ecma262.Runtime.TypedCallbacks
