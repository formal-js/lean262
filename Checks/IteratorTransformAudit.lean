import Ecma262.Runtime.IteratorTransformAudit
import Ecma262.Runtime.IteratorResumeAudit.Next
import Ecma262.Runtime.IteratorConstructors

namespace Checks.IteratorTransformAudit
open Ecma262 Ecma262.Runtime
open IteratorTransformAudit ReferenceRecords
open IteratorConstructors (Installed Linked named catalog)
open IteratorVisitAudit (counter)
open WeakConstructors (enter)
open DestructuringAudit (cleanup)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h f mid : Heap} {fn obj id err : ObjectId}
  {δ : Dispatch} {it inner : IteratorRecord} {cb x y : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

private theorem own {c : Cell} {k : Key} {v : Value}
    (seen : h.objects obj = some c) (ordinary : c.flavor = .ordinary) (plain : c.typedArray = none)
    (data : c.base.own k = some (StandardObjects.Attributes.data {} v)) :
    method dispatch obj (.get k (.object obj)) h h (.ok v) := by
  rw [← run_invoke]
  refine (ProxyAudit.exact_data seen ?_ data _).run
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,plain,ordinaryBody]

/-- The source has an own, non-callable next. Each transform still creates
a suspended helper. Calling its public next then allocates the TypeError
and completes the helper. Neither step assumes an abstract callback run. -/
def inert : Cell :=
  {base := (Ordinary.create none).put (key "next") (StandardObjects.Attributes.data {} .undefined)}

def nextMember := named .helper (lit "next") 0 .helperNext

private theorem step_failure (t : Transform) (it : IteratorRecord) (fn : Value)
    (missing : it.nextMethod = .undefined) :
    Runs δ h (lazyStep r (start it fn t)) h (.error (.fault .typeError)) := by
  have failed : ArgumentAudit.stepValue δ r it h h (.error (.fault .typeError)) := by
    simp only [ArgumentAudit.stepValue,ArgumentAudit.stepObject,ArgumentAudit.nextObject,
      missing,dispatchCall,followed_failure]
    exact ⟨rfl,rfl⟩
  cases t with
  | map => exact (map_error (i := 0)).mpr (.inl failed)
  | filter => exact (filter_error (i := 0)).mpr ⟨_,_,.nil,.inl failed⟩
  | flatMap =>
    rw [start,← IteratorVisitAudit.counter_zero]
    exact flat_error.mpr ⟨_,_,.nil,.inl (.inl failed)⟩

theorem delayed_failure (ins : Installed r h) (t : Transform) (seen : h.objects obj = some inert)
    (room : h.objects id = none) (extra : h.objects err = none) (distinct : err ≠ id) :
    ∃ fn after last c, Linked r h (Op.via t).member fn ∧
      Runs dispatch h (publicCall r (Op.via t).member (.object obj) [.object fn])
        after (.ok (.object id)) ∧
      Runs dispatch after (publicCall r nextMember (.object id) [])
        last (.error (.thrown (.object err))) ∧
      last.objects err = some (errorCell (r.errorProto (.native .typeError))) ∧
      last.objects id = some c ∧ c.helper = some ⟨r,none,.completed⟩ := by
  obtain ⟨fn,link⟩ := ins.methods _ ((Op.via t).listed r)
  let it : IteratorRecord := ⟨obj,.undefined,false⟩
  let state := HelperState.lazy (start it (.object fn) t)
  let sl : HelperSlots := ⟨r,none,.suspendedStart state⟩
  let c := IteratorConstructors.helper r (enter h r fn) state
  let after := h.set id c
  have first : Runs dispatch h (publicCall r (Op.via t).member (.object obj) [.object fn])
      after (.ok (.object id)) := by
    obtain ⟨cell,live,_,_,callable,_⟩ := link.entry.live
    have valid : slot Cell.callable (.object fn) (enter h r fn) (enter h r fn) (.ok true) :=
      .inl ⟨_,cell,⟨_,live,rfl,rfl⟩,rfl,by rw [callable]⟩
    have direct : method dispatch obj (.get (key "next") (.object obj))
        (enter h r fn) (enter h r fn) (.ok .undefined) :=
      own (show (enter h r fn).objects obj = some inert from seen) rfl rfl
        (by rw [inert,Ordinary.put]; simp)
    exact created ins link valid direct room
  have ready : Installed r after := ins.extend room c
  obtain ⟨next,route⟩ := ready.methods nextMember (by simp [nextMember,catalog])
  let before := enter after r next
  let work := IteratorResumeAudit.running before id c sl
  let active := IteratorResumeAudit.record c sl .executing
  let fault := errorCell (r.errorProto (.native .typeError))
  let failed := work.set err fault
  have current : before.objects id = some c := Heap.get_set ..
  have latest : failed.objects id = some active := by
    rw [show failed = work.set err fault from rfl,Heap.get_other _ _ _ _ distinct.symm]
    exact Heap.get_set ..
  have free : work.objects err = none := by
    change (after.set id active).objects err = none
    rw [Heap.get_other _ _ _ _ distinct]
    exact (Heap.get_other _ _ _ _ distinct).trans extra
  let last := IteratorResumeAudit.exit before failed id active sl .completed
  have path : IteratorResumeAudit.Next dispatch r before id c sl state last
      (.error (.thrown (.object err))) :=
    .failed (m := work) (.inr ⟨_,step_failure t it (.object fn) rfl,rfl⟩)
      ⟨err,free,rfl,rfl⟩ latest
  refine ⟨fn,after,{last with contexts := after.contexts},_,link,first,?_,?_,Heap.get_set ..,rfl⟩
  · rw [IteratorResumeAudit.installed (closing := false) ready route rfl]
    refine ⟨last,last,.thrown (.object err),?_,⟨rfl,rfl⟩,rfl⟩
    rw [IteratorResumeAudit.helper_at current (show c.helper = some sl from rfl)]
    exact (IteratorResumeAudit.next_resume current).mpr path
  · change (IteratorResumeAudit.set _ id _ _ .completed).objects err = _
    rw [IteratorResumeAudit.set,Heap.get_other _ _ _ _ distinct]
    exact Heap.get_set ..

/-- An open method which would perform another allocation if called.
Capturing it creates only the outer helper. A later invalid argument
changes the result to TypeError without invoking the saved method. -/
def savedSource (r : Realm) (fn : ObjectId) : Cell :=
  {base := (Ordinary.create none).put (.sym r.iteratorSymbol)
    (StandardObjects.Attributes.data {} (.object fn))}

theorem capture_now (ins : Installed r h) (link : Linked r h Op.concat.member fn)
    (seen : h.objects obj = some (savedSource r fn)) (room : h.objects id = none) :
    let item : LazyIterable := ⟨fn,obj⟩
    let cell := IteratorConstructors.helper r (enter h r fn) (.lazy (.concat [item] none))
    Runs dispatch h (publicCall r Op.concat.member .undefined [.object obj])
      (h.set id cell) (.ok (.object id)) ∧
    Runs dispatch h (publicCall r Op.concat.member .undefined [.object obj,.null])
      (h.set id (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object id))) := by
  intro item cell
  let now := enter h r fn
  obtain ⟨c,live,_,_,yes,_⟩ := link.entry.live
  have lookup : method dispatch obj (.get (.sym r.iteratorSymbol) (.object obj))
      now now (.ok (.object fn)) :=
    own (show now.objects obj = some (savedSource r fn) from seen) rfl rfl
      (by rw [savedSource,Ordinary.put]; simp)
  have take : capture dispatch r (.object obj) now now (.ok item) :=
    .inl ⟨now,obj,⟨rfl,rfl⟩,.inl ⟨now,some fn,.inl ⟨now,obj,⟨rfl,rfl⟩,
      .inl ⟨now,.object fn,lookup,.inl ⟨now,c,⟨_,live,rfl,rfl⟩,by simp [yes,success]⟩⟩⟩,
      rfl,rfl⟩⟩
  constructor
  · exact concat_created ins link (mid := now) (saved := [item])
      (.inl ⟨_,item,take,.inl ⟨_,[],⟨rfl,rfl⟩,rfl,rfl⟩⟩) room
  · rw [public_iff (op := .concat) ins link]
    refine ⟨now,_,.fault .typeError,.inr ⟨_,?_,rfl⟩,⟨id,room,rfl,rfl⟩,rfl⟩
    exact .inr ⟨_,.inl ⟨_,item,take,
      .inr ⟨_,.inr ⟨_,.inr ⟨_,⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩⟩,rfl⟩

def badReturn : Cell :=
  {base := (Ordinary.create none).put (key "return")
    (StandardObjects.Attributes.data {} (.boolean false))}

private theorem cleanup_fault (found : h.objects it.iterator = some badReturn) :
    cleanup dispatch it h h (.error (.fault .typeError)) := by
  have get : method dispatch it.iterator (.get (key "return") (.object it.iterator))
      h h (.ok (.boolean false)) :=
    own found rfl rfl (by rw [badReturn,Ordinary.put]; simp)
  exact .inr ⟨_,.inl ⟨_,_,get,rfl,rfl⟩,rfl⟩

/-- Two faulty return properties, one materialized error object. The
second lookup is performed in the heap containing the first error. -/
theorem both_fail (first : h.objects inner.iterator = some badReturn)
    (second : h.objects it.iterator = some badReturn) (room : h.objects err = none) :
    Runs dispatch h (runHelperClosure r (.lazy (.flatMap it cb .zero (some inner))) true)
      (h.set err (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object err))) := by
  have different : it.iterator ≠ err := by intro eq; rw [eq,room] at second; contradiction
  let next := h.set err (errorCell (r.errorProto (.native .typeError)))
  have retained : next.objects it.iterator = some badReturn :=
    (Heap.get_other _ _ _ _ different).trans second
  exact (return_flat _).mpr ⟨h,.error (.fault .typeError),next,.error (.thrown (.object err)),
    next,.error (.thrown (.object err)),⟨_,cleanup_fault first,rfl⟩,⟨err,room,rfl,rfl⟩,
    ⟨_,cleanup_fault retained,rfl⟩,⟨rfl,rfl⟩⟩

/-- Predicate calls at 2^53 and 2^53+1 receive the identical Number.
The first rejection advances the mathematical index despite the tie. -/
theorem filter_tie
    (first : tested δ r it cb (2^53) h mid x (.boolean false))
    (read : ArgumentAudit.stepValue δ r it mid after (.ok (some y)))
    (pass : dispatchCall δ cb .undefined [y,.number (counter (2^53))] after f (.ok (.boolean true))) :
    Runs δ h (lazyStep r (.filter it cb (previous (2^53)))) f
      (.ok (some (y,.filter it cb (some (counter (2^53)))))) := by
  have same : counter (2^53+1) = counter (2^53) := by
    rw [IteratorVisitAudit.saturated (by omega),IteratorVisitAudit.saturated (by omega)]
  apply filter_yield.mpr
  refine ⟨mid,2^53+1,.more ⟨rfl,_,_,first,rfl⟩ .nil,?_,.boolean true,⟨_,read,?_⟩,rfl⟩
  · rw [previous,same]
  · rw [same]; exact pass

end Checks.IteratorTransformAudit
