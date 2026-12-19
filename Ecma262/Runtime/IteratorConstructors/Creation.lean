module

public import Ecma262.Runtime.IteratorConstructors.Receiver
public import Ecma262.Runtime.ZipAudit.Finish
public import Ecma262.CollectionKeys.Combine

@[expose] public section

namespace Ecma262.Runtime.IteratorConstructors
open WeakConstructors (enter)
open CollectionKeys (normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {o fn obj : ObjectId} {m : Method}
  {recv v src : Value} {args : List Value} {c : Cell} {δ : Dispatch}
  {op : IteratorLazyMethod} {keyed : Bool} {state : HelperState} {it : IteratorRecord}
local notation "dispatch" => ecmaDispatch initial opts host policy

def helper (r : Realm) (h : Heap) (state : HelperState) : Cell :=
  {base := Ordinary.create (some r.iteratorHelperProto),
   helper := some ⟨r,h.contexts.head?.bind (·.origin),.suspendedStart state⟩}

theorem helper_fields (r : Realm) (h : Heap) (state : HelperState) :
    Instances.FreshOrdinary (helper r h state) r.iteratorHelperProto ∧
    (helper r h state).hasInternalSlot .UnderlyingIterators = true ∧
    (helper r h state).wrappedIterator = none :=
  ⟨Instances.skeleton _ [],rfl,rfl⟩

theorem helper_iff :
    Runs δ h (createIteratorHelper r state) final (.ok v) ↔
      ∃ o, h.objects o = none ∧ final = h.set o (helper r h state) ∧ v = .object o := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨eq,out⟩ := EnvironmentRecords.evidence cmd
      cases eq; cases out
      change Runs δ h (Program.bind (alloc (helper r h state))
        (fun id => .done (.object id))) final (.ok v) at tail
      obtain ⟨_,o,made,done⟩ := normal tail
      obtain ⟨fresh,rfl⟩ := Instances.alloc_iff.mp made
      cases done
      exact ⟨o,fresh,rfl,rfl⟩
  · rintro ⟨o,fresh,rfl,rfl⟩
    exact .step .contexts (.step (.alloc fresh) .done)

/-- Preparation may include user code. The suspended closure and its
captured state are installed only once preparation has returned normally. -/
theorem Linked.lazy_iff (link : Linked r h m fn) (tag : m.code = .lazy op) :
    Runs dispatch h (call (.object fn) recv args) final (.ok v) ↔
      ∃ mid state o, Runs dispatch (enter h r fn) (LazyFn.prepare r op recv args) mid (.ok state) ∧
        mid.objects o = none ∧ v = .object o ∧
        final = {(mid.set o (helper r mid (.lazy state))) with contexts := h.contexts} := by
  rw [link.normal_iff,tag]
  constructor
  · rintro ⟨_,run,eq⟩
    change Runs _ _ (iteratorLazy r op recv args) _ _ at run
    unfold iteratorLazy at run
    obtain ⟨mid,state,prepared,created⟩ := normal run
    obtain ⟨o,fresh,rfl,rfl⟩ := helper_iff.mp created
    exact ⟨mid,state,o,prepared,fresh,rfl,eq⟩
  · rintro ⟨mid,state,o,prepared,fresh,rfl,eq⟩
    refine ⟨_,?_,eq⟩
    change Runs _ _ (iteratorLazy r op recv args) _ _
    exact Runs.bind_normal prepared (helper_iff.mpr ⟨_,fresh,rfl,rfl⟩)

theorem Linked.zip_iff (link : Linked r h m fn) (tag : m.code = .zip keyed) :
    Runs dispatch h (call (.object fn) recv args) final (.ok v) ↔
      ∃ mid state o, Runs dispatch (enter h r fn)
        (ZipAudit.prepare r keyed (argument args 0) (argument args 1)) mid (.ok state) ∧
        ZipAudit.Valid state ∧ state.keys.isSome = keyed ∧ none ∉ state.slots ∧
        mid.objects o = none ∧ v = .object o ∧
        final = {(mid.set o (helper r mid (.zip state))) with contexts := h.contexts} := by
  rw [link.normal_iff,tag]
  constructor
  · rintro ⟨_,run,eq⟩
    change Runs _ _ (Zip.start r keyed (argument args 0) (argument args 1)) _ _ at run
    rcases (ZipAudit.start_iff _ _ _).mp run with
      ⟨mid,z,o,pre,valid,kind,all,fresh,rfl,e⟩|⟨_,_,e⟩
    · exact ⟨mid,z,o,pre,valid,kind,all,fresh,Except.ok.inj e,eq⟩
    · contradiction
  · rintro ⟨mid,z,o,pre,valid,kind,all,fresh,rfl,eq⟩
    exact ⟨_,(ZipAudit.start_iff _ _ _).mpr
      (.inl ⟨mid,z,o,pre,valid,kind,all,fresh,rfl,rfl⟩),eq⟩

def wrapper (r : Realm) (it : IteratorRecord) : Cell :=
  {base := Ordinary.create (some r.wrapForValidIteratorProto),wrappedIterator := some it}

theorem wrapper_fields (r : Realm) (it : IteratorRecord) :
    Instances.FreshOrdinary (wrapper r it) r.wrapForValidIteratorProto ∧
    (wrapper r it).hasInternalSlot .Iterated = true ∧ (wrapper r it).helper = none :=
  ⟨Instances.skeleton _ [],rfl,rfl⟩

theorem from_iff :
    Runs δ h (IteratorFn.fromSource r src) final (.ok v) ↔
      ∃ mid it after yes, Runs δ h (getIteratorFlattenable r src true) mid (.ok it) ∧
        Runs δ mid (ordinaryHasInstance r (.object r.iteratorConstructor) (.object it.iterator))
          after (.ok yes) ∧
        (if yes then final = after ∧ v = .object it.iterator
         else ∃ o, after.objects o = none ∧ final = after.set o (wrapper r it) ∧ v = .object o) := by
  unfold IteratorFn.fromSource
  constructor
  · intro run
    obtain ⟨mid,it,pre,rest⟩ := normal run
    obtain ⟨after,yes,test,last⟩ := normal rest
    refine ⟨mid,it,after,yes,pre,test,?_⟩
    cases yes
    · simp only [Bool.false_eq_true,↓reduceIte] at last ⊢
      obtain ⟨_,o,made,done⟩ := normal last
      obtain ⟨fresh,rfl⟩ := Instances.alloc_iff.mp made
      cases done
      exact ⟨o,fresh,rfl,rfl⟩
    · cases last; exact ⟨rfl,rfl⟩
  · rintro ⟨mid,it,after,yes,pre,test,last⟩
    apply Runs.bind_normal pre
    apply Runs.bind_normal test
    cases yes
    · simp only [Bool.false_eq_true,↓reduceIte] at last
      obtain ⟨_,fresh,rfl,rfl⟩ := last
      exact .step (.alloc fresh) .done
    · simp only [↓reduceIte] at last
      obtain ⟨rfl,rfl⟩ := last
      exact .done

theorem Linked.from_iff (link : Linked r h m fn) (tag : m.code = .eager .fromSource) :
    Runs dispatch h (call (.object fn) recv args) final (.ok v) ↔
      ∃ last, Runs dispatch (enter h r fn) (IteratorFn.fromSource r (argument args 0))
        last (.ok v) ∧ final = {last with contexts := h.contexts} := by
  rw [link.normal_iff,tag]; rfl

theorem wrapped (live : h.objects o = some c) (slot : c.wrappedIterator = some it) :
    Runs δ h (IteratorFn.wrapped (.object o)) h (.ok it) := by
  refine .step (.read live) ?_
  simp only [Program.bind,slot]
  exact .done

theorem wrap_next (live : h.objects o = some c) (slot : c.wrappedIterator = some it)
    (invoke : Runs δ h (call it.nextMethod (.object it.iterator)) final out) :
    Runs δ h (IteratorFn.wrapNext (.object o)) final out :=
  Runs.bind_normal (wrapped live slot) invoke

theorem wrap_return (live : h.objects o = some c) (slot : c.wrappedIterator = some it)
    (get : Runs δ h (getMethod r (.object it.iterator) (key "return")) mid (.ok (some fn)))
    (invoke : Runs δ mid (call (.object fn) (.object it.iterator)) final out) :
    Runs δ h (IteratorFn.wrapReturn r (.object o)) final out := by
  unfold IteratorFn.wrapReturn
  exact Runs.bind_normal (wrapped live slot) (Runs.bind_normal get invoke)

theorem wrap_finished (live : h.objects o = some c) (slot : c.wrappedIterator = some it)
    (get : Runs δ h (getMethod r (.object it.iterator) (key "return")) mid (.ok none))
    (create : Runs δ mid (createIterResultObject r .undefined true) final (.ok obj)) :
    Runs δ h (IteratorFn.wrapReturn r (.object o)) final (.ok (.object obj)) := by
  unfold IteratorFn.wrapReturn
  exact Runs.bind_normal (wrapped live slot) (Runs.bind_normal get (Runs.bind_normal create .done))

end Ecma262.Runtime.IteratorConstructors
