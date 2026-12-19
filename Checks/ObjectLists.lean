import Ecma262.Runtime.ObjectLists.Abrupt
import Ecma262.Runtime.ObjectLists.Partial
import Ecma262.Runtime.ObjectLists.Products

namespace Checks.ObjectLists
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ObjectLists
open ReferenceRecords StandardObjects ContainerIterators
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2200

def empty : Heap := {objects := fun _ => none,envs := fun _ => none}
def obj : ObjectId := ⟨1300⟩
def getter : ObjectId := ⟨1301⟩
def pairId : ObjectId := ⟨1302⟩
def result : ObjectId := ⟨1303⟩

def sample (r : Realm) (v : Value) :=
  (initialized empty r getter (.array .pop) r.functionProto 0 (lit "pop") (lit "pop")).set
    obj (Mutation.receiver getter v)

/-- Numeric index ordering and a deleting accessor. Each run starts
from the same heap. Reading the keys never dispatches the getter.
Reading values or key-value pairs invokes the installed pop built-in. -/
theorem deletion (r : Realm) (v : Value) :
    let h := sample r v
    let after := Mutation.returned r h obj getter v
    let pairs := Mutation.product r h obj getter v pairId
    Runs (ecmaDispatch r) h (ObjectFn.enumerate .key r (.object obj))
      (pairHeap r h result (.string (lit "0")) (.string (lit "1"))) (.ok (.object result)) ∧
    Runs (ecmaDispatch r) h (ObjectFn.enumerate .value r (.object obj))
      (single r after result v) (.ok (.object result)) ∧
    Runs (ecmaDispatch r) h (ObjectFn.enumerate .pair r (.object obj))
      (single r pairs result (.object pairId)) (.ok (.object result)) ∧
    (after.objects obj).bind (fun c => c.base.own (key "1")) = none ∧
    pairs.objects pairId = some (pairCell r (.string (lit "0")) v) := by
  intro h after pairs
  have found : h.objects obj = some (Mutation.receiver getter v) := Heap.get_set ..
  have cb : ArrayFolds.Sparse.Pop r h getter := by
    refine ⟨builtFunction r (.array .pop) r.functionProto 0 (lit "pop") (lit "pop"),
      (Heap.get_other _ _ _ _ (by decide : getter ≠ obj)).trans (Heap.get_set ..),
      rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ar := TemplateAudit.ecma r {} {} none
  have free : h.objects result = none := by
    simp only [h,sample,initialized,Heap.get_other _ _ _ _ (by decide : result ≠ obj),
      Heap.get_other _ _ _ _ (by decide : result ≠ getter)]
    rfl
  have pfree : h.objects pairId = none := by
    simp only [h,sample,initialized,Heap.get_other _ _ _ _ (by decide : pairId ≠ obj),
      Heap.get_other _ _ _ _ (by decide : pairId ≠ getter)]
    rfl
  have room : pairs.objects result = none := by
    simp only [pairs,Mutation.product,pairHeap,
      Heap.get_other _ _ _ _ (by decide : result ≠ pairId)]
    exact Mutation.kept found free
  refine ⟨?_,?_,?_,?_,Heap.get_set ..⟩
  · rw [←run,run_enumerate ar,enumerate,objectFor,followed_success,
        resume (Mutation.keys found)]
    unfold ObjectLists.materialize
    rw [←run_array ar,ArrayIteration.pair_iff ar]
    exact .inl ⟨_,result,⟨_,free,rfl,rfl⟩,rfl,rfl⟩
  · rw [←run,run_enumerate ar,enumerate,objectFor,followed_success]
    exact .inl ⟨_,_,Mutation.values found cb,one r (Mutation.kept found free) v⟩
  · rw [←run,run_enumerate ar,enumerate,objectFor,followed_success]
    exact .inl ⟨pairs,_,Mutation.pairs found cb pfree,one r room _⟩
  · have live : after.objects obj = some (Mutation.changed getter v) :=
      Heap.get_set ((WeakConstructors.enter h r getter).set obj (Mutation.deleted getter v)) obj _
    rw [live]
    rfl

/-- A non-enumerable, writable string property is updated before a
failed symbol assignment. The remainder of the source list is arbitrary. -/
theorem partial_write (r : Realm) (s : SymbolId) (v : Value) (rest : List Value) :
    let h := (empty.set obj (Partial.input s v)).set result (Partial.target s)
    let f := h.set result (Partial.changed s v)
    Runs (ecmaDispatch r) h (ObjectFn.assign r (.object result)
      (.null :: .undefined :: .object obj :: rest)) f (.error (.fault .typeError)) ∧
    (f.objects result).bind (fun c => c.base.own (key "x")) =
      some ⟨.data v true,false,true⟩ ∧
    (f.objects result).bind (fun c => c.base.own (.sym s)) =
      some ⟨.data .undefined false,true,true⟩ := by
  intro h f
  have src : h.objects obj = some (Partial.input s v) :=
    (Heap.get_other _ _ _ _ (by decide : obj ≠ result)).trans (Heap.get_set ..)
  have seen : f.objects result = some (Partial.changed s v) := Heap.get_set ..
  rw [←run,ObjectLists.run_assign,seen]
  exact ⟨Partial.stopped src (Heap.get_set ..) rest,rfl,by
    simp [Partial.changed,Partial.target,Ordinary.put,key]⟩

/-- The non-enumerable string remains in the own names query, but
not in the enumerable string list. Symbols are filtered by identity. -/
theorem projection (r : Realm) (s : SymbolId) :
    let h := empty.set obj (Partial.target s)
    Runs (ecmaDispatch r) h (getOwnPropertyKeys r (.object obj) false) h
      (.ok [.string (lit "x")]) ∧
    Runs (ecmaDispatch r) h (getOwnPropertyKeys r (.object obj) true) h (.ok [.symbol s]) ∧
    Runs (ecmaDispatch r) h (enumerableOwnProperties r obj .key) h (.ok []) := by
  intro h
  have live : h.objects obj = some (Partial.target s) := Heap.get_set ..
  have ok : Enumeration.Immediate.Plain (Partial.target s) := ⟨rfl,rfl⟩
  have keys : (Partial.target s).base.ownPropertyKeys = [key "x",.sym s] :=
    Partial.order s .null
  rw [←run,←run,←run]
  rw [run_own,run_own,run_entries (TemplateAudit.ecma r {} {} none),
    Ecma262.Runtime.ObjectLists.projection live ok,Ecma262.Runtime.ObjectLists.projection live ok,plain_keys live ok,keys]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩

end Checks.ObjectLists
