module

public import Ecma262.Runtime.ObjectLists.Mutation

@[expose] public section

namespace Ecma262.Runtime.ObjectLists
open ReferenceRecords ContainerIterators
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h : Heap} {o cb id pairId : ObjectId} {v : Value}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- No cardinality assumption on the caller's list. The only initial
resource needed for returning it as an Array is a fresh object location. -/
theorem possible (r : Realm) (vs : List Value) (free : h.objects id = none) :
    ∃ f, array r vs h f (.ok id) := by
  have complete (vs : List Value) (a : Heap) (i : Nat) (c : Cell) :
      ∃ f, Placed id a c i vs f := by
    induction vs generalizing a i c with
    | nil => exact ⟨_,rfl⟩
    | cons v rest ih =>
      obtain ⟨s,fmt⟩ := Number.ToString.total (Number.ofInt i) decimal
      let b := DestructuringAudit.Fresh.install c (DestructuringAudit.Fresh.lengthAfter i)
        i (.str s) v
      obtain ⟨f,tail⟩ := ih (a.set id b) (i+1) b
      exact ⟨f,s,fmt,tail⟩
  obtain ⟨f,steps⟩ := complete vs (h.set id (ArrayInstances.initial r 0)) 0 (ArrayInstances.initial r 0)
  exact ⟨f,id,free,rfl,steps⟩

def single (r : Realm) (h : Heap) (id : ObjectId) (v : Value) :=
  (h.set id (ArrayInstances.initial r 0)).set id (firstCell r v)

theorem one (r : Realm) (free : h.objects id = none) (v : Value) :
    ObjectLists.materialize r [v] h (single r h id v) (.ok (.object id)) := by
  obtain ⟨s,fmt⟩ := Number.ToString.total (Number.ofInt 0) decimal
  have idx : Ordinary.arrayIndex (.str s) = some 0 :=
    (DestructuringAudit.Fresh.array_index fmt).mpr ⟨rfl,by decide⟩
  have eq : Key.str s = key "0" := ArrayInstances.index_unique idx (by decide +kernel)
  have real : s = lit "0" := Key.str.inj eq
  subst s
  exact .inl ⟨_,id,⟨id,free,rfl,_,fmt,rfl⟩,rfl,rfl⟩

namespace Mutation
open ArrayFolds.Sparse (Pop)

theorem kept (found : h.objects o = some (receiver cb v)) (free : h.objects id = none) :
    (returned r h o cb v).objects id = none := by
  have ne : id ≠ o := by rintro rfl; rw [found] at free;cases free
  exact (Heap.get_other _ _ _ _ ne).trans ((Heap.get_other _ _ _ _ ne).trans free)

def product (r : Realm) (h : Heap) (o cb : ObjectId) (v : Value) (pairId : ObjectId) :=
  pairHeap r (returned r h o cb v) pairId (.string (lit "0")) v

theorem pairs (found : h.objects o = some (receiver cb v)) (live : Pop r h cb)
    (free : h.objects pairId = none) :
    entries dispatch r o .pair h (product r h o cb v pairId) (.ok [.object pairId]) := by
  have plain : Enumeration.Immediate.Plain (receiver cb v) := ⟨rfl,rfl⟩
  let f := product r h o cb v pairId
  have ne : o ≠ pairId := by rintro rfl; rw [found] at free;cases free
  have now : f.objects o = some (changed cb v) :=
    (Heap.get_other _ _ _ _ ne).trans ((Heap.get_other _ _ _ _ ne).trans
      ((Heap.get_other _ _ _ _ ne).trans (Heap.get_set ..)))
  rw [entries,resume (snapshot found plain),order,walk]
  refine followed_ok.mpr ⟨f,[.object pairId],?_,?_⟩
  · exact .inl ⟨h,_,⟨_,_,found,rfl,.done⟩,.inl ⟨_,_,getter found live,
      .inl ⟨f,pairId,⟨_,kept found free,rfl,rfl⟩,rfl,rfl⟩⟩⟩
  rw [walk]
  refine followed_ok.mpr ⟨f,[.object pairId],?_,?_⟩
  · exact followed_ok.mpr ⟨_,_,⟨_,_,now,rfl,.done⟩,rfl,rfl⟩
  rw [walk]
  exact followed_ok.mpr ⟨_,[.object pairId],followed_ok.mpr ⟨_,_,⟨_,_,now,rfl,.done⟩,rfl,rfl⟩,rfl,rfl⟩

/-- An actual installed Object.entries call, including nested entry
allocation, result allocation and restoration of the caller's stack. -/
theorem public_pairs (ins : ObjectPublic.Installed r h) (recv : Value)
    (found : h.objects o = some (receiver cb v)) (live : Pop r h cb)
    (free : h.objects pairId = none) (space : h.objects id = none) (sep : id ≠ pairId) :
    ∃ f, Runs dispatch h (ObjectPublic.publicCall r (.ctor .entries) recv [.object o])
      f (.ok (.object id)) ∧ f.contexts = h.contexts ∧
      f.objects pairId = some (pairCell r (.string (lit "0")) v) ∧
      f.objects id = some (firstCell r (.object pairId)) ∧
      f.objects o = some (changed cb v) := by
  obtain ⟨fn,_,bridge⟩ := installed (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins .entries recv [.object o]
  let a := WeakConstructors.enter h r fn
  let m := product r a o cb v pairId
  let z := single r m id (.object pairId)
  have vacant : m.objects id = none :=
    (Heap.get_other _ _ _ _ sep).trans ((Heap.get_other _ _ _ _ sep).trans
      ((Heap.get_other _ _ _ _ sep).trans (kept (h := a) found space)))
  have first : o ≠ pairId := by rintro rfl; rw [found] at free;cases free
  have second : o ≠ id := by rintro rfl; rw [found] at space;cases space
  refine ⟨{z with contexts := h.contexts},(bridge _ _).mpr ?_,rfl,?_,Heap.get_set ..,?_⟩
  · refine ⟨z,?_,rfl⟩
    change enumerate _ _ (.object o) .pair a z _
    rw [enumerate,objectFor,followed_success]
    exact .inl ⟨m,_,pairs (h := a) found (live.after rfl) free,one _ vacant _⟩
  · exact (Heap.get_other _ _ _ _ sep.symm).trans
      ((Heap.get_other _ _ _ _ sep.symm).trans (Heap.get_set ..))
  · simp only [z,single,m,product,pairHeap,Heap.get_other _ _ _ _ first,
      Heap.get_other _ _ _ _ second]
    exact Heap.get_set ..

end Mutation
end Ecma262.Runtime.ObjectLists
