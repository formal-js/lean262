module

public import Ecma262.Runtime.EnumerationAudit.Integration
public import Ecma262.Runtime.ReferenceRecords.Private

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Enumeration

/-- Iterator result objects are fresh ordinary objects. We only need
dispatch agreement on DefineOwnProperty of such objects. -/
def ResultMethods (δ : Dispatch) : Prop :=
  ∀ stack obj (b : Ordinary) k d,
    δ.body stack obj {base := b} (.defineOwn k d) =
      ordinaryBody obj {base := b} (.defineOwn k d)

theorem basic_results : ResultMethods basic := fun _ _ _ _ _ => rfl

def initialResult (r : Realm) : Cell := {base := .create (some r.objectProto)}

def hasValue (r : Realm) (v : Value) : Cell :=
  {base := (initialResult r).base.put (key "value") ⟨.data v true,true,true⟩}

def hasDone (r : Realm) (v : Value) (done : Bool) : Cell :=
  {base := (hasValue r v).base.put (key "done") ⟨.data (.boolean done) true,true,true⟩}

def publish (r : Realm) (h : Heap) (obj : ObjectId) (v : Value) (done : Bool) : Heap :=
  ((h.set obj (initialResult r)).set obj (hasValue r v)).set obj (hasDone r v done)

variable {δ : Dispatch} {h mid final : Heap} {r : Realm} {obj id : ObjectId} {cell : Cell}
    {p : Program α} {k : α → Program β}

private def Exact (δ : Dispatch) (h : Heap) (p : Program α) (after : Heap) (value : α) : Prop :=
  ∀ {final out}, Runs δ h p final out ↔ final = after ∧ out = .ok value

private theorem Exact.bind_iff (first : Exact δ h p mid x) :
    Runs δ h (Program.bind p k) final out ↔ Runs δ mid (k x) final out := by
  unfold Exact at first
  simp only [Conventions.question_iff,first,Except.ok.injEq]
  constructor
  · rintro (⟨_,_,⟨rfl,rfl⟩,next⟩|⟨_,⟨_,bad⟩,_⟩)
    · exact next
    · contradiction
  · exact fun next => .inl ⟨_,_,⟨rfl,rfl⟩,next⟩

private theorem write_exact (found : h.objects obj = some cell) :
    Exact δ h (write obj newCell) (h.set obj newCell) () := by
  intro final out
  change ReferenceRecords.run δ _ _ _ _ ↔ _
  rw [ReferenceRecords.run_write]
  exact and_iff_right ⟨_,found⟩

private theorem define_exact (ordinary : ResultMethods δ) (found : h.objects obj = some {base := b})
    (change : b.defineOwnProperty name (dataDescriptor v) = (true,b')) :
    Exact δ h (createDataPropertyOrThrow obj name v) (h.set obj {base := b'}) () := by
  have method : Exact δ h (invoke obj (.defineOwn name (dataDescriptor v)))
      (h.set obj {base := b'}) true := by
    intro final out
    unfold ResultMethods at ordinary
    simp only [Conventions.method_iff,found,Option.some.injEq,exists_and_left,exists_eq_left',ordinary,
      ordinaryBody,change,saveChange,ite_true,Bind.bind,pure]
    rw [Exact.bind_iff (write_exact found)]
    exact EnvironmentRecords.finish_iff
  intro final out
  simp only [createDataPropertyOrThrow,checkSuccess,createDataProperty,Bind.bind,method.bind_iff]
  exact EnvironmentRecords.finish_iff

theorem create_iff (ordinary : ResultMethods δ) :
    Runs δ h (createIterResultObject r v done) final out ↔
      ∃ obj, h.objects obj = none ∧ final = publish r h obj v done ∧ out = .ok obj := by
  let initial := initialResult r
  let props := fun obj => do
    createDataPropertyOrThrow obj (key "value") v
    createDataPropertyOrThrow obj (key "done") (.boolean done)
    return obj
  change Runs δ h (Program.bind (alloc initial) props) final out ↔ _
  have make (obj : ObjectId) :
      Exact δ (h.set obj initial) (props obj) (publish r h obj v done) obj := by
    have vSet : Exact δ (h.set obj initial) (createDataPropertyOrThrow obj (key "value") v)
        ((h.set obj initial).set obj (hasValue r v)) () :=
      define_exact ordinary (h.get_set obj initial) rfl
    have dSet : Exact δ ((h.set obj initial).set obj (hasValue r v))
        (createDataPropertyOrThrow obj (key "done") (.boolean done)) (publish r h obj v done) () :=
      define_exact ordinary ((h.set obj initial).get_set obj (hasValue r v)) rfl
    intro last result
    simp only [props,Bind.bind,vSet.bind_iff,dSet.bind_iff]
    exact EnvironmentRecords.finish_iff
  have allocates {mid out} : Runs δ h (alloc initial) mid out ↔
      ∃ obj, h.objects obj = none ∧ mid = h.set obj initial ∧ out = .ok obj := by
    change ReferenceRecords.run δ _ _ _ _ ↔ _
    rw [ReferenceRecords.run_alloc]; rfl
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,_,first,next⟩|⟨_,failed,_⟩)
    · obtain ⟨obj,free,rfl,eq⟩ := allocates.mp first
      cases eq; exact ⟨_,free,(make _).mp next⟩
    · obtain ⟨_,_,_,bad⟩ := allocates.mp failed; contradiction
  · rintro ⟨obj,free,ok⟩
    exact .inl ⟨_,_,allocates.mpr ⟨_,free,rfl,rfl⟩,(make obj).mpr ok⟩

def deliver (r : Realm) (h : Heap) (id : ObjectId) (cell : Cell) (f : Frontier)
    (result : Option JSString) (obj : ObjectId) : Heap :=
  publish r (h.set id {cell with forInIterator := some (parked f)}) obj
    ((result.map Value.string).getD .undefined) result.isNone

private theorem write_for_in (found : h.objects id = some cell) :
    Exact δ h (writeForIn id state) (h.set id {cell with forInIterator := some state}) () := by
  intro final out
  simp only [writeForIn,Bind.bind,read_at found]
  exact write_exact found

private theorem delivered_at (ordinary : ResultMethods δ) (found : h.objects id = some cell) :
    Runs δ h (finishBuffered r id f result) final out ↔
      ∃ obj, h.objects obj = none ∧ final = deliver r h id cell f result obj ∧
        out = .ok (.object obj) := by
  simp only [finishBuffered,Bind.bind,pure,Exact.bind_iff (write_for_in found)]
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,obj,first,next⟩|⟨_,failed,_⟩)
    · obtain ⟨_,free,rfl,eq⟩ := (create_iff ordinary).mp first
      cases eq; cases next
      have other : obj ≠ id := by
        rintro rfl
        rw [Heap.get_set] at free
        contradiction
      rw [Heap.get_other _ _ _ _ other] at free
      exact ⟨obj,free,rfl,rfl⟩
    · obtain ⟨_,_,_,bad⟩ := (create_iff ordinary).mp failed; contradiction
  · rintro ⟨obj,free,rfl,rfl⟩
    have other : obj ≠ id := by rintro rfl; rw [found] at free; contradiction
    exact .inl ⟨_,obj,(create_iff ordinary).mpr
      ⟨obj,by rw [Heap.get_other _ _ _ _ other]; exact free,rfl,rfl⟩,.done⟩

theorem finish_iff (ordinary : ResultMethods δ) :
    Runs δ h (finishBuffered r id f result) final out ↔
      ∃ cell obj, h.objects id = some cell ∧ h.objects obj = none ∧
        final = deliver r h id cell f result obj ∧ out = .ok (.object obj) := by
  constructor
  · intro run
    have live : ∃ cell, h.objects id = some cell := by
      cases run with
      | step cmd tail =>
        obtain ⟨cell,found,_,_⟩ := EnvironmentRecords.evidence cmd
        exact ⟨_,found⟩
    obtain ⟨cell,found⟩ := live
    obtain ⟨obj,fresh,rfl,rfl⟩ := (delivered_at ordinary found).mp run
    exact ⟨cell,obj,found,fresh,rfl,rfl⟩
  · rintro ⟨cell,obj,found,rest⟩
    exact (delivered_at ordinary found).mpr ⟨obj,rest⟩

theorem deliver_parked (other : id ≠ obj) :
    (deliver r h id cell f result obj).objects id = some {cell with forInIterator := some (parked f)} := by
  simp only [deliver,publish,Heap.get_other _ _ _ _ other,Heap.get_set]

theorem deliver_result :
    (deliver r h id cell f result obj).objects obj =
      some (hasDone r ((result.map Value.string).getD .undefined) result.isNone) :=
  Heap.get_set _ _ _

theorem deliver_guard (vary : h.enumerations id = some .varying) :
    (deliver r h id cell f result obj).enumerations id = some .varying :=
  remains_variable _ _ _ _ (remains_variable _ _ _ _ (remains_variable _ _ _ _
    (remains_variable _ _ _ _ vary)))

/-- Completion of a buffered choice installs the actual resulting
frontier in the original iterator, and allocates a separate ordinary
iterator-result object. Only a failed internal method can throw. -/
theorem buffered_ok (ordinary : ResultMethods δ) :
    Buffered r δ id h f final (.ok value) ↔
      ∃ mid g result cell obj, Answer δ h f mid g result ∧ mid.objects id = some cell ∧
        mid.objects obj = none ∧ final = deliver r mid id cell g result obj ∧
        value = .object obj := by
  unfold Buffered
  simp only [finish_iff ordinary,Except.ok.injEq,reduceCtorEq,and_false,exists_false,or_false]
  constructor
  · rintro ⟨_,_,_,answer,_,_,found,free,rfl,rfl⟩
    exact ⟨_,_,_,_,_,answer,found,free,rfl,rfl⟩
  · rintro ⟨_,_,_,_,_,answer,found,free,rfl,rfl⟩
    exact ⟨_,_,_,answer,_,_,found,free,rfl,rfl⟩

theorem buffered_error (ordinary : ResultMethods δ) :
    Buffered r δ id h f final (.error err) ↔ Interrupted δ h f final err := by
  simp [Buffered,finish_iff ordinary]

end Ecma262.Runtime.Enumeration
