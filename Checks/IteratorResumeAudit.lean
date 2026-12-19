import Ecma262.Runtime.IteratorResumeAudit
import Ecma262.Runtime.IteratorWindowAudit.Take
import Checks.RealmLayout

namespace Checks.IteratorResumeAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.IteratorResumeAudit
open Ecma262.Runtime.ReferenceRecords
open Ecma262.Runtime.Enumeration (publish hasDone)
open Ecma262.Runtime.IteratorWindowAudit (take_one prepared count Count limit_ok)
open Ecma262.Runtime.PromiseAudit (Code)
open Checks.RealmLayout (empty)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2200

variable {r initial owner : Realm} {h f : Heap} {closing : Bool}
local notation "dispatch" => ecmaDispatch initial

def it : IteratorRecord := ⟨⟨1001⟩,.object ⟨1002⟩,false⟩
def target : ObjectId := ⟨1003⟩
def obj : ObjectId := ⟨1004⟩
def bound : ObjectId := ⟨1005⟩
def first : ObjectId := ⟨1006⟩
def second : ObjectId := ⟨1007⟩

def sourceBase : Cell :=
  {base := (Ordinary.create none).put (key "next") ⟨.data it.nextMethod true,true,true⟩}

def start (r owner : Realm) (closing : Bool) :=
  ((empty.set it.iterator sourceBase).set ⟨1002⟩
    (StandardObjects.builtFunction r .iteratorIdentity r.functionProto 0
      (lit "[Symbol.iterator]") (lit "[Symbol.iterator]"))).set target
    (StandardObjects.builtFunction owner (builtin closing) owner.functionProto 0
      (label closing) (label closing))

def input : HelperState := .lazy (.take it .one)
def tail : HelperState := .lazy (.take it .zero)
def ready (r owner : Realm) (closing : Bool) :=
  let base := start r owner closing
  base.set obj (IteratorConstructors.helper r base input)
def linked (r owner : Realm) (closing : Bool) :=
  (ready r owner closing).set bound
    (FunctionBind.fresh (some owner.functionProto) false target (.object obj) [])
def scene (r owner : Realm) (closing : Bool) :=
  (linked r owner closing).set it.iterator (source bound it.nextMethod)

theorem make (r owner : Realm) (closing : Bool) :
    let s := start r owner closing
    Runs dispatch s (iteratorLazy r .take (.object it.iterator) [.number .one])
      (ready r owner closing) (.ok (.object obj)) ∧
    Runs dispatch (ready r owner closing) (boundFunctionCreate target (.object obj) [])
      (linked r owner closing) (.ok bound) ∧
    Runs dispatch (linked r owner closing)
      (createDataPropertyOrThrow it.iterator (key "return") (.object bound))
      (scene r owner closing) (.ok ()) ∧
    Callback owner (scene r owner closing) it obj target bound closing := by
  intro s
  have next : Runs dispatch s (get it.iterator (key "next")) s (.ok it.nextMethod) := by
    have src : s.objects it.iterator = some sourceBase := rfl
    refine .step (.invoke src (body := ordinaryGet it.iterator (key "next") (.object it.iterator)) rfl ?_) .done
    exact .step (.invoke src (body := .done (sourceBase.base.own (key "next"))) rfl .done) .done
  have valid : IteratorWindowAudit.check dispatch r .take it.iterator [.number .one] s s
      (.ok (.take .one)) := by
    apply Or.inl
    refine ⟨s,.one,ArrayFrom.guarded_ok.mpr (limit_ok.mpr ⟨.one,.finite 1,?_,?_,?_,?_⟩),rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact (by decide +kernel : count .one = some (.finite 1))
    · change 1 < 2^53; decide
    · decide +kernel
  refine ⟨?_,?_,?_,rfl,⟨FunctionBind.fresh (some owner.functionProto) false target (.object obj) [],
      rfl,rfl,rfl,rfl,rfl⟩,⟨StandardObjects.builtFunction owner (builtin closing) owner.functionProto 0
        (label closing) (label closing),rfl,rfl,rfl,rfl⟩,by decide,by decide,by decide⟩
  · change run dispatch (iteratorLazy r IteratorWindowAudit.Op.take.tag _ _) _ _ _
    rw [IteratorWindowAudit.run_lazy]
    exact .inl ⟨s,.take it .one,prepared.mpr ⟨s,_,_,valid,IteratorWindowAudit.checked valid,
      Conventions.method_iff.mp next,rfl⟩,obj,rfl,rfl,rfl⟩
  · have targetHere : (ready r owner closing).objects target =
        some (StandardObjects.builtFunction owner (builtin closing) owner.functionProto 0
          (label closing) (label closing)) := rfl
    cases closing <;> exact .step (.invoke targetHere (body := .done (some owner.functionProto)) rfl .done)
      (.step (.read targetHere) (.step (.alloc (o := bound) rfl) .done))
  · have src : (linked r owner closing).objects it.iterator = some sourceBase := rfl
    exact .step (.invoke src (body := saveChange it.iterator sourceBase
      (true,(source bound it.nextMethod).base)) rfl (.step (.write src) .done)) .done

private theorem first_step (live : h.objects it.iterator = some (source bound it.nextMethod))
    (identity : Code r h ⟨1002⟩ .iteratorIdentity) :
    advance dispatch r input h h (.ok (some (.undefined,tail))) := by
  have runIdentity : Runs dispatch h (call it.nextMethod (.object it.iterator)) h
      (.ok (.object it.iterator)) :=
    (identity.call_iff _ _).mpr (PromiseAudit.States.active_normal.mpr ⟨_,.done,rfl⟩)
  have missing (k : Key) (absent : (source bound it.nextMethod).base.own k = none) :
      method dispatch it.iterator (.get k (.object it.iterator)) h h (.ok .undefined) := by
    apply Conventions.method_iff.mp
    refine .step (.invoke live (body := ordinaryGet it.iterator k (.object it.iterator)) rfl ?_) .done
    refine .step (.invoke live (body := .done none) ?_ .done) ?_
    · change some (Program.done ((source bound it.nextMethod).base.own k)) = _
      rw [absent]
    exact .step (.invoke live (body := .done none) rfl .done) .done
  have one : ArgumentAudit.stepValue dispatch r it h h (.ok (some .undefined)) := by
    change run _ _ _ _ _ at runIdentity
    rw [run_call] at runIdentity
    have next : ArgumentAudit.nextObject dispatch it none h h (.ok it.iterator) :=
      .inl ⟨h,_,runIdentity,rfl,rfl⟩
    have complete : ArgumentAudit.completed dispatch r it.iterator h h (.ok false) :=
      .inl ⟨h,_,missing (key "done") rfl,rfl,rfl⟩
    exact .inl ⟨h,some it.iterator,.inl ⟨h,_,next,.inl ⟨h,_,complete,rfl,rfl⟩⟩,
      .inl ⟨h,_,missing (key "value") rfl,rfl,rfl⟩⟩
  exact lazy_iff.mpr ⟨_,take_one one,rfl⟩

def firstCell (r owner : Realm) (closing : Bool) :=
  IteratorConstructors.helper r (start r owner closing) input

def slots (r : Realm) : HelperSlots := ⟨r,none,.suspendedStart input⟩

def suspended (r owner : Realm) (closing : Bool) :=
  paused (scene r owner closing) obj (firstCell r owner closing) (slots r) first .undefined tail

theorem yield_once (r owner caller : Realm) (closing : Bool) :
    let h := scene r owner closing
    let f := suspended r owner closing
    Runs dispatch h (iteratorHelper caller (.object obj) false) f (.ok (.object first)) ∧
    f.objects obj = some (record (firstCell r owner closing) (slots r) (.suspendedYield tail)) ∧
    f.objects first = some (hasDone r .undefined false) ∧
    f.contexts = h.contexts ∧ Callback owner f it obj target bound closing ∧
    f.objects second = none := by
  intro h f
  obtain ⟨_,_,_,cb⟩ := make (initial := initial) r owner closing
  have live : h.objects obj = some (firstCell r owner closing) := rfl
  let work := running h obj (firstCell r owner closing) (slots r)
  have identity : Code r work ⟨1002⟩ .iteratorIdentity :=
    ⟨StandardObjects.builtFunction r .iteratorIdentity r.functionProto 0
      (lit "[Symbol.iterator]") (lit "[Symbol.iterator]"),rfl,rfl,rfl,rfl⟩
  have step := first_step (initial := initial) rfl identity
  have free : h.objects first = none := rfl
  obtain ⟨ran,current,value,stack,kept⟩ := pause (δ := dispatch) (r := caller)
    (sl := slots r) (fun _ _ _ _ _ => rfl) live rfl (.inl rfl) free step
  exact ⟨ran,current,value,stack,cb.paused free kept,rfl⟩


/-- The same source carries a bound next or return callback. Return
before the first step allows that callback to obtain a fresh done
object. Returning after the first step instead exposes the callback's
TypeError and still leaves the helper completed. -/
theorem reentry (r owner caller : Realm) (closing : Bool) :
    let h := scene r owner closing
    let mid := suspended r owner closing
    let complete := record (firstCell r owner closing) (slots r) .completed
    ∃ early late,
      Runs dispatch h (iteratorHelper caller (.object obj) true) early (.ok (.object second)) ∧
      early.objects first = some (hasDone owner .undefined true) ∧
      early.objects second = some (hasDone caller .undefined true) ∧
      early.objects obj = some complete ∧ early.contexts = h.contexts ∧
      Runs dispatch h (iteratorHelper caller (.object obj) false) mid (.ok (.object first)) ∧
      mid.objects first = some (hasDone r .undefined false) ∧
      Runs dispatch mid (iteratorHelper caller (.object obj) true) late (.error (.thrown (.object second))) ∧
      late.objects second = some (errorCell (owner.errorProto (.native .typeError))) ∧
      late.objects obj = some complete ∧ late.contexts = h.contexts := by
  intro h mid complete
  obtain ⟨_,_,_,cb⟩ := make (initial := initial) r owner closing
  have live : h.objects obj = some (firstCell r owner closing) := rfl
  obtain ⟨early,closed,one,two,stack⟩ := cb.early (initial := initial) (opts := {}) (host := {})
    (policy := none) (r := caller) (sl := slots r) (state := input) (id := first) (outer := second)
    live rfl rfl rfl rfl rfl (by decide)
  obtain ⟨step,current,package,back,callback,fresh⟩ :=
    yield_once (initial := initial) r owner caller closing
  obtain ⟨late,mark,err,restore⟩ := callback.late (initial := initial) (opts := {}) (host := {})
    (policy := none) (r := caller) (sl := {slots r with status := .suspendedYield tail})
    (state := tail) current rfl rfl rfl fresh
  exact ⟨_,_,early,one,two,closed,stack,step,package,late,err,mark,restore.trans back⟩

/-- Even an empty zip resumes its saved frame once. Completion creates
a result in the method's realm. All subsequent calls allocate a new
result and never re-enter the saved frame. -/
theorem zip (r caller other : Realm) (mode : ZipMode) (keyed : Bool)
    (closing : Bool) :
    let state : HelperState := .zip ⟨[],mode,[],if keyed then some [] else none⟩
    let cell := IteratorConstructors.helper r empty state
    let ready := empty.set obj cell
    let closed := record cell ⟨r,none,.suspendedStart state⟩ .completed
    ∃ h f, Runs dispatch empty (createIteratorHelper r state) ready (.ok (.object obj)) ∧
      Runs dispatch ready (iteratorHelper caller (.object obj) false) h (.ok (.object first)) ∧
      h.objects obj = some closed ∧ h.objects first = some (hasDone caller .undefined true) ∧
      Runs dispatch h (iteratorHelper other (.object obj) closing) f (.ok (.object second)) ∧
      f.objects obj = some closed ∧ f.objects second = some (hasDone other .undefined true) ∧
      f.contexts = [] := by
  intro state cell ready closed
  let sl : HelperSlots := ⟨r,none,.suspendedStart state⟩
  let work := running ready obj cell sl
  let last := IteratorResumeAudit.exit ready work obj (record cell sl .executing) sl .completed
  have live : ready.objects obj = some cell := rfl
  have step : advance dispatch r state work work (.ok none) :=
    zip_iff.mpr ⟨_,.done,rfl⟩
  have run : Runs dispatch ready (iteratorHelper caller (.object obj) false)
      (publish caller last first .undefined true) (.ok (.object first)) :=
    (next_iff (fun _ _ _ _ _ => rfl) live (sl := sl) rfl (.inl rfl)).mpr
      (.exhausted (id := first) (latest := record cell sl .executing) step rfl rfl)
  have saved : (publish caller last first .undefined true).objects obj = some closed := rfl
  exact ⟨_,_,IteratorConstructors.helper_iff.mpr ⟨obj,rfl,rfl,rfl⟩,run,saved,rfl,
    (completed (sl := {sl with status := .completed}) saved rfl rfl).mpr ⟨second,rfl,rfl,rfl⟩,
    rfl,rfl,rfl⟩


end Checks.IteratorResumeAudit
