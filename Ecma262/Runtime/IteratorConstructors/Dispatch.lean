module

public import Ecma262.Runtime.IteratorConstructors.Installation
public import Ecma262.Runtime.WeakConstructors.Dispatch
public import Ecma262.Runtime.PromiseAudit.States.Control

@[expose] public section

namespace Ecma262.Runtime.IteratorConstructors
open StandardObjects
open WeakConstructors (enter wrap Entry)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {m : Method} {fn o p err : ObjectId}
  {c : Cell} {args : List Value} {recv : Value} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Installed.plain (live : Installed r h) {site : Site}
    (ne : site ≠ .constructor) : ∃ parent, Plain h (site.target r) parent := by
  cases site
  · contradiction
  · exact ⟨_,live.parents (r.iteratorProto,r.objectProto) (by simp [hierarchy])⟩
  · exact ⟨_,live.parents (r.iteratorHelperProto,r.iteratorProto) (by simp [hierarchy])⟩
  · exact ⟨_,live.parents (r.wrapForValidIteratorProto,r.iteratorProto) (by simp [hierarchy])⟩
  · exact ⟨_,live.parents (r.asyncIteratorProto,r.objectProto) (by simp [hierarchy])⟩
  · exact ⟨_,live.parents (r.asyncFromSyncIteratorProto,r.asyncIteratorProto) (by simp [hierarchy])⟩

theorem Installed.sync (live : Installed r h) : Plain h r.iteratorProto r.objectProto :=
  live.parents (r.iteratorProto,r.objectProto) (by simp [hierarchy])

theorem Installed.async (live : Installed r h) : Plain h r.asyncIteratorProto r.objectProto :=
  live.parents (r.asyncIteratorProto,r.objectProto) (by simp [hierarchy])

theorem Plain.get {k : Key} {value : Value} {attrs : Attributes}
    (live : Plain h o p) (desc : own h o k = some (attrs.data value)) (recv : Value) :
    Runs dispatch h (invoke o (.get k recv)) h (.ok value) := by
  obtain ⟨c,found,flavor,plain,_⟩ := live.live
  simp only [own,found,Option.bind_some] at desc
  refine .step (.invoke found (body := ordinaryGet o k recv) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,flavor,plain,objectDispatch,ordinaryBody]
  · refine .step (.invoke found (body := .done (some (attrs.data value))) ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,flavor,plain,objectDispatch,ordinaryBody,desc]

theorem Installed.static {k : Key} {value : Value} {attrs : Attributes}
    (live : Installed r h) (desc : own h r.iteratorConstructor k = some (attrs.data value))
    (recv : Value) :
    Runs dispatch h (invoke r.iteratorConstructor (.get k recv)) h (.ok value) := by
  obtain ⟨c,found,_,tag,_⟩ := live.ctor.live
  simp only [own,found,Option.bind_some] at desc
  refine .step (.invoke found (body := ordinaryGet r.iteratorConstructor k recv) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody]
  · refine .step (.invoke found (body := .done (some (attrs.data value))) ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,tag,builtinBody,ordinaryBody,desc]

theorem Linked.lookup (link : Linked r h m fn) (live : Installed r h) (recv : Value) :
    Runs dispatch h (invoke (m.site.target r) (.get m.prop recv)) h (.ok (.object fn)) := by
  by_cases eq : m.site = .constructor
  · have desc := link.descriptor
    rw [eq] at desc ⊢
    exact live.static desc recv
  · obtain ⟨_,owner⟩ := live.plain eq
    exact owner.get link.descriptor recv

theorem Installed.lookup (live : Installed r h) (member : m ∈ catalog r) :
    ∃ fn, Runs dispatch h (get (m.site.target r) m.prop) h (.ok (.object fn)) ∧ Linked r h m fn := by
  obtain ⟨fn,link⟩ := live.methods m member
  exact ⟨fn,link.lookup live _,link⟩

/-- Preserve the original receiver on a real inherited lookup, including
a later accessor call. No assumption about the receiver's internal slots
beyond ordinary dispatch and absence of a shadowing property. -/
theorem inherited {k : Key} (found : h.objects o = some c) (kind : c.flavor = .ordinary)
    (plain : c.typedArray = none) (parent : c.base.prototype = some p)
    (missing : c.base.own k = none)
    (next : Runs dispatch h (invoke p (.get k (.object o))) final out) :
    Runs dispatch h (get o k) final out := by
  refine .step (response := out) (h' := final) (.invoke found (body := ordinaryGet o k (.object o)) ?_ ?_) ?_
  · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody]
  · refine .step (.invoke found (body := .done none) ?_ .done) ?_
    · simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody,missing]
    · refine .step (.invoke found (body := .done (some p)) ?_ .done) next
      simp [ecmaDispatch,runtimeDispatch,kind,plain,objectDispatch,ordinaryBody,parent]
  · exact .done

def Code.program (r : Realm) (recv : Value) (args : List Value) : Code → Program Value
  | .ctor => do return .object (← iteratorConstructor r none)
  | .identity => return recv
  | .helperNext => iteratorHelper r recv false
  | .helperReturn => iteratorHelper r recv true
  | .eager op => iteratorEager r op recv args
  | .lazy op => iteratorLazy r op recv args
  | .zip keyed => Zip.start r keyed (argument args 0) (argument args 1)
  | .async op => asyncIterator r op recv args

theorem Code.equation (code : Code) :
    builtinCall r fn code.builtin recv args opts = code.program r recv args := by
  cases code <;> rfl

theorem Linked.call_iff (link : Linked r h m fn) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
    Runs dispatch h (wrap r fn (m.code.program r recv args)) final out := by
  rw [link.entry.call_iff,Code.equation]

theorem Linked.normal_iff (link : Linked r h m fn) :
    Runs dispatch h (call (.object fn) recv args) final (.ok value) ↔
      ∃ last, Runs dispatch (enter h r fn) (m.code.program r recv args) last (.ok value) ∧
        final = {last with contexts := h.contexts} := by
  rw [link.call_iff]
  exact PromiseAudit.States.active_normal

theorem Linked.identity (link : Linked r h m fn)
    (id : m.code = .identity ∨ m.code = .async .identity) (recv : Value) (args : List Value) :
    Runs dispatch h (call (.object fn) recv args) h (.ok recv) := by
  apply link.normal_iff.mpr
  refine ⟨enter h r fn,?_,rfl⟩
  rcases id with eq|eq <;> rw [eq] <;> exact .done

theorem Linked.promiseCode (link : Linked r h m fn) : PromiseAudit.Code r h fn m.code.builtin := by
  obtain ⟨c,found,owner,tag,callable,_⟩ := link.entry.live
  exact ⟨c,found,tag,owner,callable⟩

end Ecma262.Runtime.IteratorConstructors
