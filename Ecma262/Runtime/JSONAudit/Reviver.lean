module

public import Ecma262.Runtime.JSONAudit.Raw

@[expose] public section

namespace Ecma262.Runtime.JSONAudit
open JSON
open WeakConstructors (enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {o fn root context result err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {s : JSString}
  {source : JSString} {value : Value}

open Revive

/-- The two distinct ordinary objects created before the reviver is
called on a primitive root. The source is its original token spelling. -/
def beforeCall (h : Heap) (r : Realm) (root context : ObjectId) (value : Value) (source : JSString) :=
  ((afterWrap h r root value).set context (empty r)).set context
    (field r (key "source") (.string source))

def parameters (value : Value) (context : ObjectId) :=
  [Value.string JSString.empty,value,.object context]

theorem getField {k : Key} (cell : h.objects o = some (field r k value)) :
    Runs (ecmaDispatch initial opts host policy) h (get o k) h (.ok value) := by
  refine .step (.invoke cell (body := ordinaryGet o k (.object o)) rfl ?_) .done
  refine .step (.invoke cell (body := .done ((field r k value).base.own k)) rfl .done) ?_
  simp only [field,Ordinary.put,ite_true]
  exact .done

theorem putField (cell : h.objects o = some (empty r)) (k : Key) (v : Value) :
    Runs (ecmaDispatch initial opts host policy) h (createDataPropertyOrThrow o k v)
      (h.set o (field r k v)) (.ok ()) :=
  .step (.invoke cell (body := saveChange o (empty r) (true,(field r k v).base)) rfl
    (.step (.write cell) .done)) .done

def rootRecord (source : JSString) (v : Value) : ParseRecord :=
  {node := .atom source v,name := JSString.empty,value := v}

theorem visitPrimitive (simple : value.kind ≠ .object)
    (space : h.objects context = none) (different : context ≠ root) :
    Runs (ecmaDispatch initial opts host policy) (afterWrap h r root value)
      (visit r root JSString.empty (some (rootRecord source value)))
      (beforeCall h r root context value source)
      (.ok (.walk ⟨root,JSString.empty,value,context⟩ .leaf)) := by
  let wrapped := afterWrap h r root value
  have fresh : wrapped.objects context = none := by
    simp only [wrapped,afterWrap,Heap.get_other _ _ _ _ different,space]
  have get := getField (Heap.get_set (h.set root (empty r)) root (field r (.str JSString.empty) value))
    (initial := initial) (opts := opts) (policy := policy) (host := host)
  have create : Runs (ecmaDispatch initial opts host policy) wrapped (ordinaryObjectCreate (some r.objectProto))
      (wrapped.set context (empty r)) (.ok context) := .step (.alloc fresh) .done
  unfold visit
  apply Runs.bind_normal get
  apply Runs.bind_normal create
  have same : corresponding (some (rootRecord source value)) value = some (rootRecord source value) := by
    simp [corresponding,rootRecord,Value.sameValue]
  rw [same]
  have put := putField (Heap.get_set wrapped context (empty r)) (key "source") (.string source)
    (initial := initial) (opts := opts) (policy := policy) (host := host)
  cases value <;> first | contradiction | exact Runs.bind_normal put .done

/-- The root callback's exact completion survives. In particular undefined
is returned as is, without a Delete or a redefinition on the wrapper. -/
theorem callLeaf {δ : Dispatch} {name : JSString} {record : Option ParseRecord}
    (start : Runs δ h (visit r root name record) mid
      (.ok (.walk ⟨root,name,value,context⟩ .leaf)))
    (called : Runs δ mid (call (.object fn) (.object root) [.string name,value,.object context])
      final out) :
    Runs δ h (internalizeJSONProperty r root name fn record) final out := by
  apply Conventions.repeat_iff.mpr
  refine .more (h' := mid) (next := (.walk ⟨root,name,value,context⟩ .leaf,[]))
    (Runs.bind_normal start .done) ?_
  cases out with
  | error => exact .abrupt (.bind_abrupt called)
  | ok v => exact .more (next := (.deliver v,[])) (.bind_normal called .done) (.stop .done)

theorem parsePrimitive (doc : Parser.document r.options.roundUp s = some (.atom source value))
    (simple : value.kind ≠ .object)
    (free : h.objects root = none) (space : h.objects context = none) (different : context ≠ root)
    (live : h.objects fn = some c) (yes : c.callable = true)
    (called : Runs (ecmaDispatch initial opts host policy) (beforeCall h r root context value source)
      (call (.object fn) (.object root) (parameters value context)) final out) :
    Runs (ecmaDispatch initial opts host policy) h (JSON.parse r (.string s) (.object fn)) final out := by
  have parsed : parseJSON r s = .done ⟨.atom source value,value⟩ := by rw [parseJSON,doc]; rfl
  have callable : Runs (ecmaDispatch initial opts host policy) h (isCallable (.object fn)) h (.ok true) := by
    refine .step (.read live) ?_
    simp only [Program.bind,yes]
    exact .done
  have make : Runs (ecmaDispatch initial opts host policy) h (ordinaryObjectCreate (some r.objectProto))
      (h.set root (empty r)) (.ok root) := .step (.alloc free) .done
  have put := putField (Heap.get_set h root (empty r)) (.str JSString.empty) value
    (initial := initial) (opts := opts) (policy := policy) (host := host)
  unfold JSON.parse
  apply Runs.bind_normal (a := s) (h' := h) (show Runs _ h (interpret (toJSString r.options (.string s))) h (.ok s) from .done)
  rw [parsed]
  apply Runs.bind_normal callable
  apply Runs.bind_normal make
  apply Runs.bind_normal put
  exact callLeaf (visitPrimitive simple space different) called

end Ecma262.Runtime.JSONAudit
