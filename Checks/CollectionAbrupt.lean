import Ecma262.Runtime.CollectionAbrupt

namespace Checks.CollectionAbrupt
open Ecma262 Ecma262.Collections Ecma262.CollectionOrder Ecma262.Runtime
open Ecma262.Runtime.CollectionAbrupt Ecma262.Runtime.WeakConstructors

variable {caller owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h start m after final : Heap} {fn obj : ObjectId}
  {cell receiver : Cell} {it : IteratorRecord} {args : List Value} {raw : Abrupt}

local notation "dispatch" => ecmaDispatch caller opts host policy
local notation "activeHeap" => enter h owner fn

/-- Disjointness and superset pass a *normal* pending completion. A
method failure therefore supersedes the intended false return, including
its effects, whereas a pending throw would take precedence. -/
theorem precedence (reason : Value) :
    IteratorRecord.closeDecision (.ok ()) (.error raw) = .error raw ∧
    IteratorRecord.closeDecision (α := Unit) (.error (.thrown reason)) (.error raw) =
      .error (.thrown reason) := ⟨rfl,rfl⟩

/-- From an actual cross-realm call, after arbitrarily many successful
iterator steps, a missing member triggers return. A primitive reply
allocates exactly one TypeError after all return-method mutations. -/
theorem primitive_short_circuit {xs data current copied : SetData} {record : SetRecord}
    {events : Events} {k v : Value} {method id : ObjectId} {middle lookup : Heap}
    (live : h.objects fn = some cell) (realm : cell.realm = some owner)
    (code : cell.flavor = .builtin (.set (.combine .superset))) (enabled : cell.callable = true)
    (recv : h.objects obj = some receiver) (brand : receiver.setData = some xs)
    (get : Runs dispatch activeHeap (interpret (getSetRecord owner.options (argument args 0)))
      start (.ok record))
    (seen : Runs dispatch start (setEntries obj) start (.ok data))
    (branch : record.size.le (size data) = true)
    (openIt : Runs dispatch start (getIteratorFromMethod (argument args 0) record.keysMethod)
      m (.ok it))
    (copy : Runs dispatch m (setEntries obj) m (.ok copied))
    (passed : KeysPrefix ⟨dispatch,owner,obj,argument args 0,record⟩ it true m events middle)
    (step : Runs dispatch middle (it.takeValue owner) after (.ok (some k)))
    (read : Runs dispatch after (setEntries obj) after (.ok current))
    (miss : setHas current k = false)
    (got : Runs dispatch after (GetReturn owner it) lookup (.ok (some method)))
    (invoke : Runs dispatch lookup (InvokeReturn it method) final (.ok v))
    (primitive : v.kind ≠ .object) (fresh : final.objects id = none) :
    Runs dispatch h (call (.object fn) (.object obj) args)
      {(final.set id (errorCell (owner.errorProto (.native .typeError)))) with contexts := h.contexts}
      (.error (.thrown (.object id))) := by
  apply (call_iff (op := .combine .superset) live realm code enabled).mpr
  refine ⟨final,_,.fault .typeError,?_,⟨id,fresh,rfl,rfl⟩,rfl⟩
  have initial : Runs dispatch activeHeap (setEntries obj) activeHeap (.ok xs) := by
    unfold setEntries
    apply Runs.bind_normal (show Runs dispatch activeHeap (Ecma262.Runtime.read obj) activeHeap
      (.ok receiver) from .step (.read recv) .done)
    rw [brand]; exact .done
  refine .inr ⟨_,obj,.done,.inr ⟨_,_,initial,.inr ⟨_,_,get,.inr ⟨data,seen,?_⟩⟩⟩⟩
  apply (predicate_error (p := ⟨dispatch,owner,obj,argument args 0,record⟩)
    (op := .superset) (by simp) seen).mpr
  rw [SumProof.take_value] at step
  exact ⟨branch,.inr ⟨_,it,openIt,.inr ⟨copied,events,middle,copy,passed,
    .inr ⟨after,_,step,.inr ⟨k,current,rfl,read,miss,
      .inl (.inr ⟨lookup,method,got,.inr ⟨v,invoke,primitive,rfl⟩⟩)⟩⟩⟩⟩⟩

/-- A throw from a Map callback propagates the same value. The post-call
heap survives, with only the caller's original context stack restored. -/
theorem map_throw {xs current : MapData} {pos : Nat} {j : Cursor} {k v reason : Value}
    (live : h.objects fn = some cell) (realm : cell.realm = some owner)
    (code : cell.flavor = .builtin (.map .forEach)) (enabled : cell.callable = true)
    (recv : h.objects obj = some receiver) (brand : receiver.mapData = some xs)
    (check : Runs dispatch activeHeap (isCallable (argument args 0)) start (.ok true))
    (passed : Prefix (EachMove ⟨dispatch,mapEntries,fun _ val => val,obj,argument args 0,
        argument args 1⟩) start (.active 0) m (.active pos))
    (read : Runs dispatch m (mapEntries obj) after (.ok current))
    (hit : next current (.active pos) = (some (k,v),j))
    (throwing : Runs dispatch after (call (argument args 0) (argument args 1) [v,k,.object obj])
       final (.error (.thrown reason))) :
    Runs dispatch h (call (.object fn) (.object obj) args)
      {final with contexts := h.contexts} (.error (.thrown reason)) := by
  apply (call_iff (op := .mapEach) live realm code enabled).mpr
  refine ⟨final,final,.thrown reason,?_,⟨rfl,rfl⟩,rfl⟩
  have initial : Runs dispatch activeHeap (mapEntries obj) activeHeap (.ok xs) := by
    unfold mapEntries
    apply Runs.bind_normal (show Runs dispatch activeHeap (Ecma262.Runtime.read obj) activeHeap
      (.ok receiver) from .step (.read recv) .done)
    rw [brand]; exact .done
  exact .inr ⟨_,obj,.done,.inr ⟨_,_,initial,.inr ⟨_,_,_,check,passed,
    .inr ⟨_,_,_,_,_,read,hit,throwing⟩⟩⟩⟩

end Checks.CollectionAbrupt
