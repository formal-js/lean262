module

public import Ecma262.Runtime.ArrayIteration.Create
public import Ecma262.Runtime.ArraySearch.Indices

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayIteration
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (Entry enter wrap)
open StandardConstructors.Generic (iterCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o g fn id pairId err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value : Value} {kind : IterKind}
  {c source latest : Cell} {i len n : Nat} {it live : ArrayIterator}
local notation "dispatch" => ecmaDispatch initial opts host policy

open TemplateAudit (Exact)
open ContainerIterators (pairHeap pairCell firstCell)
open StandardConstructors.Array (fill fill_cons)
open DestructuringAudit.Fresh (Ready install ready_new index_run)
open Enumeration (publish hasDone)
open OperatorsAudit (followed_assoc)

private theorem key_exact (δ : Dispatch) (h : Heap) (k : Key)
    (index : Ordinary.arrayIndex k = some i) :
    Exact δ h (indexKey i) h k ∧ ∃ s, k = .str s ∧ (Number.ofInt i).ToString decimal s := by
  obtain ⟨j,idx,render⟩ := TemplateAudit.key_at δ h (i := i) (by have := ArrayInstances.index_bound index; omega)
  cases ArrayInstances.index_unique idx index
  obtain ⟨_,s,fmt,eq⟩ := (index_run _ _ _ _).mp render.run
  cases eq
  exact ⟨render,_,rfl,fmt⟩

private theorem exact_fill (arrays : TemplateAudit.Arrays δ) (r : Realm) (a b : Value) :
    Exact δ (h.set id (ArrayInstances.initial r 0)) (fill id 0 [a,b])
      (pairHeap r h id a b) id := by
  let start := h.set id (ArrayInstances.initial r 0)
  let mid := start.set id (firstCell r a)
  have k0 : Ordinary.arrayIndex (.str (lit "0")) = some 0 := by decide +kernel
  have k1 : Ordinary.arrayIndex (.str (lit "1")) = some 1 := by decide +kernel
  obtain ⟨read0,s,eq0,fmt0⟩ := key_exact δ start _ k0
  obtain ⟨read1,t,eq1,fmt1⟩ := key_exact δ mid _ k1
  cases eq0; cases eq1
  have interim : Ready (firstCell r a) 1 := ((ready_new r).install fmt0 a).ready
  rw [fill_cons,fill_cons]
  refine read0.bind (((ready_new r).definition arrays (Heap.get_set ..) fmt0 a).bind ?_)
  exact read1.bind ((interim.definition arrays (Heap.get_set ..) fmt1 b).bind
    (Exact.done _ _ _))

def pair (r : Realm) (a b : Value) : Effect ObjectId := fun h f out =>
  ∃ id, h.objects id = none ∧ f = pairHeap r h id a b ∧ out = .ok id

/-- Each successful key-value result materializes exactly one fresh Array,
then writes its two indices using the array exotic operations. -/
theorem pair_iff (arrays : TemplateAudit.Arrays δ) (r : Realm) (a b : Value) :
    run δ (createArrayFromList r [a,b]) = pair r a b := by
  funext h f out
  apply propext
  change Runs _ _ (Program.bind (alloc (ArrayInstances.initial r 0)) (fun id => fill id 0 [a,b])) _ _ ↔ _
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,make,tail⟩
    change run δ (alloc _) _ _ _ at make
    rw [run_alloc] at make
    obtain ⟨id,free,rfl,rfl⟩ := make
    exact ⟨id,free,(exact_fill arrays r a b f out).mp tail⟩
  · rintro ⟨id,free,rfl,rfl⟩
    exact ⟨_,_,.step (.alloc free) .done,(exact_fill arrays r a b).run⟩

def presentation (r : Realm) (v : Value) (done : Bool) : Effect Value := fun h f out =>
  ∃ id, h.objects id = none ∧ f = publish r h id v done ∧ out = .ok (.object id)

theorem presentation_iff (r : Realm) (v : Value) (done : Bool) :
    run dispatch (do return .object (← createIterResultObject r v done)) = presentation r v done := by
  funext h final out
  apply propext
  simp only [Bind.bind,run,Conventions.steps_iff,Enumeration.create_iff
    (show Enumeration.ResultMethods dispatch from fun _ _ _ _ _ => rfl)]
  constructor
  · rintro ⟨_,_,⟨_,free,rfl,rfl⟩,tail⟩
    cases tail
    exact ⟨_,free,rfl,rfl⟩
  · rintro ⟨_,free,rfl,rfl⟩
    exact ⟨_,_,⟨_,free,rfl,rfl⟩,.done⟩

theorem result_cell (done : Bool) (go : presentation r v done h final (.ok (.object id))) :
    h.objects id = none ∧ final.objects id = some (hasDone r v done) ∧
    (hasDone r v done).base.prototype = some r.objectProto ∧
    (hasDone r v done).base.own (key "value") = some (DestructuringAudit.Fresh.data v) ∧
    (hasDone r v done).base.own (key "done") = some (DestructuringAudit.Fresh.data (.boolean done)) := by
  obtain ⟨_,fresh,rfl,eq⟩ := go
  cases eq
  exact ⟨fresh,Heap.get_set ..,rfl,rfl,rfl⟩

def projected (δ : Dispatch) (r : Realm) (o : ObjectId) (i : Nat) : IterKind → Effect Value
  | .key => success (.number (.ofInt i))
  | .value => followed (ArraySearch.keyAt i) fun k => method δ o (.get k (.object o))
  | .pair => followed (ArraySearch.keyAt i) fun k =>
      followed (method δ o (.get k (.object o))) fun v =>
        followed (pair r (.number (.ofInt i)) v) fun id => success (.object id)

theorem projection :
    run dispatch (ContainerIterators.Array.project r o i kind) = projected dispatch r o i kind := by
  cases kind <;>
    simp only [ContainerIterators.Array.project,projected,Bind.bind,pure,get,run_bind,
      run_done,ArraySearch.run_key,run_invoke,pair_iff (TemplateAudit.ecma initial opts host policy)]

end Ecma262.Runtime.ArrayIteration
