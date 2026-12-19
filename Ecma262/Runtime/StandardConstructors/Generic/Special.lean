module

public import Ecma262.Runtime.StandardConstructors.Generic.Copies
public import Ecma262.Runtime.StableSort

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors.Generic
open StandardObjects ArrayFn
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r caller : Realm} {h final : Heap} {o fresh cb methodId : ObjectId} {fn c : Cell}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
  {n : Nat} {w : Bool}


def iterCell (r : Realm) (o : ObjectId) (kind : Collections.IterKind) : Cell :=
  {base := Ordinary.create (some r.arrayIteratorProto),arrayIterator := some {target := some o,kind}}

theorem iterators (r : Realm) (o : ObjectId) (kind : Collections.IterKind)
    (free : h.objects fresh = none) :
    Runs δ h (arrayIter r (.object o) kind)
      (h.set fresh (iterCell r o kind)) (.ok (.object fresh)) :=
  .step (.alloc free) .done

def pushed (r : Realm) (h : Heap) (methodId : ObjectId) : Heap :=
  {h with contexts := {realm := r,function := some methodId} :: h.contexts}

theorem lift {op : Builtin} {args : List Value} {v : Value}
    (method : h.objects methodId = some c) (owner : c.realm = some r)
    (code : c.flavor = .builtin op) (callable : c.callable = true)
    (run : Runs (ecmaDispatch caller opts host policy) (pushed r h methodId)
      (builtinCall r methodId op (.object o) args opts) final (.ok v)) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object methodId) (.object o) args)
      {final with contexts := h.contexts} (.ok v) := by
  let current : ExecutionContext := {realm := r,function := some methodId}
  refine .step (.read method) ?_
  simp only [Program.bind,callable,ite_true]
  apply (StringInstances.invoke_iff method (p := withContext current (exposeThrow r
    (builtinCall r methodId op (.object o) args opts))) ?_).mpr
  · exact withContext_restores _ h _ current _ _ (run.expose_normal r)
  · simp [ecmaDispatch,runtimeDispatch,code,builtinBody,owner,current]

def joined (cb : ObjectId) : Cell :=
  {(sized 0 false) with base :=
    (sized 0 false).base.put (key "join") ⟨.data (.object cb) true,false,true⟩}

/-- A transferred join is looked up on the ordinary receiver and
called with that same receiver in a fresh built-in context. -/
theorem stringified (r : Realm) (found : h.objects o = some (joined cb))
    (callback : h.objects cb = some fn) (owner : fn.realm = some r)
    (code : fn.flavor = .builtin (.array .join)) (ok : fn.callable = true) :
    Runs (ecmaDispatch caller opts host policy) h (arrayToString r (.object o))
      h (.ok (.string JSString.empty)) := by
  let d := ecmaDispatch caller opts host policy
  have read : Runs d h (get o (key "join")) h (.ok (.object cb)) :=
    readOwn (w := true) (e := false) (config := true) found rfl rfl rfl
  have callable : Runs d h (isCallable (.object cb)) h (.ok true) := by
    refine .step (.read callback) ?_
    simp only [Program.bind,ok]; exact .done
  have len : (joined cb).base.own lengthKey = some (ArrayInstances.lengthProp 0 false) := by
    simp [joined,Ordinary.put,show lengthKey ≠ key "join" from by decide,(size 0 false).2.2.1]
  have inner : Runs d (pushed r h cb)
      (builtinCall r cb (.array .join) (.object o) [] opts)
      (pushed r h cb) (.ok (.string JSString.empty)) := by
    change Runs d _ (arrayMethod r .join (.object o) []) _ _
    apply Runs.bind_normal (asReceiver (h := pushed r h cb) found rfl rfl len (by decide) r)
    simp only [joinIndexedProperties,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
    exact .done
  apply Runs.bind_normal (show Runs d h (toObject r (.object o)) h (.ok o) from .done)
  apply Runs.bind_normal read
  apply Runs.bind_normal callable
  exact lift (final := pushed r h cb) callback owner code ok inner

theorem empty_sort {chosen : Sort.Policy} (installed : δ.sortPolicy = some chosen)
    (o : ObjectId) (cmp : Sort.Comparison) (holes : Sort.Holes) :
    Runs δ h (SortDispatch.indexed o 0 cmp holes) h (.ok []) := by
  have collect : Runs δ h (Sort.collect o 0 holes) h (.ok []) := by
    simp only [Sort.collect,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
    exact .done
  have one : Runs δ h (SortDispatch.advance o cmp [] []) h (.ok (.inr [])) := by
    refine .step (.sortNext installed) ?_
    cases pick : chosen.next o [] h [] with
    | compare i j => exact Fin.elim0 i
    | finish π => exact .done
  apply Runs.bind_normal collect
  exact .loop (.stop one) .done

def sortedHeap (copy : Bool) (r : Realm) (h : Heap) (fresh : ObjectId) :=
  if copy then h.set fresh (blank r 0) else h

theorem sorted (r : Realm) (chosen : Sort.Policy) (copy : Bool)
    (found : h.objects o = some receiverCell) (free : h.objects fresh = none) :
    Runs (ecmaDispatch caller opts host (some chosen)) h
      (sortBuiltin r false copy (.object o) .undefined)
      (sortedHeap copy r h fresh) (.ok (.object (if copy then fresh else o))) := by
  let d := ecmaDispatch caller opts host (some chosen)
  have lookup : Runs d h (get o lengthKey) h (.ok .undefined) := by
    refine .step (.invoke found (body := ordinaryGet o lengthKey (.object o)) rfl ?_) .done
    exact .step (.invoke found (body := .done none) rfl .done)
      (.step (.invoke found (body := .done none) rfl .done) .done)
  have len : Runs d h (lengthOfArrayLike r o) h (.ok 0) := by
    apply Runs.bind_normal lookup
    exact .done
  let mode : Sort.Mode := if copy then .copy else .inPlace
  have prep : Runs d h (Sort.prepare r mode (.object o) .undefined)
      (sortedHeap copy r h fresh) (.ok ⟨o,0,if copy then fresh else o⟩) := by
    simp only [Sort.prepare,ne_eq,not_true_eq_false,ite_false]
    apply Runs.bind_normal (show Runs d h (toObject r (.object o)) h (.ok o) from .done)
    apply Runs.bind_normal len
    cases copy
    · exact .done
    · exact .step (.alloc free) .done
  let q : SortDispatch.Request := ⟨r,false,mode,.object o,.undefined⟩
  change Runs d h q.execute _ _
  apply Runs.bind_normal prep
  cases copy
  · -- Array.prototype.sort returns the zero-length receiver at once.
    exact .done
  · apply Runs.bind_normal (empty_sort (chosen := chosen) (δ := d) rfl o q.compare q.holes)
    change Runs d _ (Sort.writeResult mode ⟨o,0,fresh⟩ []) _ _
    simp only [Sort.writeResult,List.zipIdx_nil,List.forIn_nil,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
    exact .done


end Ecma262.Runtime.StandardConstructors.Generic
