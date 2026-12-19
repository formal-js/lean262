module

public import Ecma262.Runtime.IteratorResumeAudit.Next
public import Ecma262.Runtime.FunctionBind.Exotic

@[expose] public section

namespace Ecma262.Runtime.IteratorResumeAudit
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

variable {r initial : Realm} {h m f : Heap} {δ : Dispatch} {obj fn id : ObjectId}
  {c : Cell} {sl : HelperSlots} {state : HelperState} {status : HelperStatus}
  {closing : Bool} {recv v : Value} {args : List Value}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

local notation "dispatch" => ecmaDispatch initial opts host policy
open WeakConstructors (enter)
open Enumeration (publish)
open FunctionBind (Bound)
open PromiseAudit (Code)
open ZipAudit (Cleanup)
variable {it : IteratorRecord} {bound : ObjectId} {owner : Realm}

/-- An ordinary underlying iterator can acquire a return property
whose value is a bound call to the helper itself. The two functions
are independent of the realm of either active iterator. -/
def source (bound : ObjectId) (next : Value) : Cell :=
  let base := (Ordinary.create none).put (key "next") ⟨.data next true,true,true⟩
  {base := base.put (key "return") ⟨.data (.object bound) true,true,true⟩}

structure Callback (owner : Realm) (h : Heap) (it : IteratorRecord) (obj fn bound : ObjectId)
    (closing : Bool) : Prop where
  src : h.objects it.iterator = some (source bound it.nextMethod)
  bind : Bound h bound fn (.object obj) [] false
  code : Code owner h fn (builtin closing)
  separate : it.iterator ≠ obj ∧ bound ≠ obj ∧ fn ≠ obj

theorem Callback.kept (callback : Callback owner h it obj fn bound closing)
    (keep : ∀ o, o ≠ obj → m.objects o = h.objects o) :
    Callback owner m it obj fn bound closing := by
  obtain ⟨src,⟨_,found,data⟩,⟨_,live,typ⟩,a,b,d⟩ := callback
  exact ⟨(keep _ a).trans src,⟨_,(keep _ b).trans found,data⟩,
    ⟨_,(keep _ d).trans live,typ⟩,a,b,d⟩

theorem Callback.lookup (cb : Callback owner h it obj fn bound closing) :
    Runs dispatch h (getMethod r (.object it.iterator) (key "return")) h (.ok (some bound)) := by
  obtain ⟨_,found,_,_,yes,_⟩ := cb.bind.live
  let k := key "return"
  have read : Runs dispatch h (get it.iterator k) h (.ok (.object bound)) := by
    refine .step (.invoke cb.src (body := ordinaryGet it.iterator k (.object it.iterator)) rfl ?_) .done
    exact .step (.invoke cb.src (body := .done ((source bound it.nextMethod).base.own k)) rfl .done) .done
  apply Runs.bind_normal read
  refine .step (.read found) ?_
  simp only [Program.bind,yes,ite_true]
  exact .done

theorem Callback.cycle (cb : Callback owner h it obj fn bound closing)
    (live : h.objects obj = some c) (present : c.helper = some sl)
    (busy : sl.status = .executing) (free : h.objects id = none) :
    Runs dispatch h (ZipAudit.closing r it)
      (h.set id (errorCell (owner.errorProto (.native .typeError))))
      (.error (.thrown (.object id))) := by
  apply Runs.bind_normal cb.lookup
  have bad : Runs dispatch h (call (.object bound) (.object it.iterator))
      (h.set id (errorCell (owner.errorProto (.native .typeError))))
      (.error (.thrown (.object id))) :=
    cb.bind.call_iff.mpr ((recursive cb.code live present busy).mpr ⟨_,free,rfl,rfl⟩)
  exact Conventions.question_iff.mpr (.inr ⟨_,bad,rfl⟩)

theorem Callback.again (cb : Callback owner h it obj fn bound closing)
    (live : h.objects obj = some c) (present : c.helper = some sl)
    (complete : sl.status = .completed) (free : h.objects id = none) :
    Runs dispatch h (ZipAudit.closing r it)
      (publish owner h id .undefined true) (.ok (some (.object id))) := by
  apply Runs.bind_normal cb.lookup
  have called : Runs dispatch h (call (.object bound) (.object it.iterator))
      (publish owner h id .undefined true) (.ok (.object id)) :=
    cb.bind.call_iff.mpr ((callback_done cb.code live present complete).mpr ⟨_,free,rfl,rfl⟩)
  exact Runs.bind_normal called .done


/-- Before first next, the recursive call sees completed, so both
the inner and outer calls return ordinary done objects. The inner
result is allocated in the borrowed callback's realm. -/
theorem Callback.early (cb : Callback owner h it obj fn bound closing)
    (live : h.objects obj = some c) (present : c.helper = some sl)
    (start : sl.status = .suspendedStart state) (openOne : state.openIterators = [it])
    {outer : ObjectId} (free : h.objects id = none) (space : h.objects outer = none)
    (apart : outer ≠ id) :
    let closed := set h obj c sl .completed
    let mid := publish owner closed id .undefined true
    let last := publish r mid outer .undefined true
    Runs dispatch h (iteratorHelper r (.object obj) true) last (.ok (.object outer)) ∧
    last.objects obj = some (record c sl .completed) ∧
    last.objects id = some (Enumeration.hasDone owner .undefined true) ∧
    last.objects outer = some (Enumeration.hasDone r .undefined true) ∧
    last.contexts = h.contexts := by
  intro closed mid last
  have ne : id ≠ obj := by rintro rfl; rw [live] at free; contradiction
  have no : outer ≠ obj := by rintro rfl; rw [live] at space; contradiction
  have inClosed : closed.objects obj = some (record c sl .completed) := Heap.get_set ..
  have inner : closed.objects id = none := (Heap.get_other _ _ _ _ ne).trans free
  have outerFree : mid.objects outer = none := by
    simp only [mid,publish,closed,set,Heap.get_other _ _ _ _ apart,Heap.get_other _ _ _ _ no,space]
  have inside : Callback owner closed it obj fn bound closing :=
    cb.kept fun _ diff => Heap.get_other _ _ _ _ diff
  refine ⟨?_,?_,?_,Heap.get_set ..,rfl⟩
  · rw [start_return live present start,openOne]
    refine .inl ⟨mid,[.ok (some (.object id))],?_,done_iff.mpr ⟨_,outerFree,rfl,rfl⟩⟩
    exact .cons (q := .ok ()) ⟨rfl,rfl⟩
      (inside.again inClosed rfl rfl inner) (.nil ⟨rfl,rfl⟩)
  · simp only [last,mid,publish,Heap.get_other _ _ _ _ no.symm,Heap.get_other _ _ _ _ ne.symm]
    exact inClosed
  · simp only [last,publish,Heap.get_other _ _ _ _ apart.symm]
    exact Heap.get_set ..

/-- On a suspended yield, the same underlying return callback reenters
an executing helper. Its TypeError is propagated by identity, the
generator is completed, and both activation frames are popped. -/
theorem Callback.late (cb : Callback owner h it obj fn bound closing)
    (live : h.objects obj = some c) (present : c.helper = some sl)
    (yielded : sl.status = .suspendedYield state) (openOne : state.openIterators = [it])
    (free : h.objects id = none) :
    let working := running h obj c sl
    let error := errorCell (owner.errorProto (.native .typeError))
    let mid := working.set id error
    let last := exit h mid obj (record c sl .executing) sl .completed
    Runs dispatch h (iteratorHelper r (.object obj) true) last (.error (.thrown (.object id))) ∧
    last.objects obj = some (record c sl .completed) ∧ last.objects id = some error ∧
    last.contexts = h.contexts := by
  intro working error mid last
  have ne : id ≠ obj := by rintro rfl; rw [live] at free; contradiction
  have inWorking : working.objects obj = some (record c sl .executing) := Heap.get_set ..
  have inner : working.objects id = none := (Heap.get_other _ _ _ _ ne).trans free
  have inside : Callback owner working it obj fn bound closing :=
    cb.kept fun _ diff => Heap.get_other _ _ _ _ diff
  refine ⟨?_,Heap.get_set ..,(Heap.get_other _ _ _ _ ne).trans (Heap.get_set ..),rfl⟩
  rw [yield_return live present yielded,openOne]
  refine ⟨mid,[.error (.thrown (.object id))],.error (.thrown (.object id)),record c sl .executing,?_,(Heap.get_other _ _ _ _ ne.symm).trans inWorking,
    rfl,rfl⟩
  exact .cons (q := .ok none) ⟨rfl,rfl⟩
    (inside.cycle inWorking rfl rfl inner) (.nil ⟨rfl,rfl⟩)


end Ecma262.Runtime.IteratorResumeAudit
