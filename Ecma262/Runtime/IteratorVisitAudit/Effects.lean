module

public import Ecma262.Runtime.IteratorVisitAudit.Infinite

@[expose] public section

namespace Ecma262.Runtime.IteratorVisitAudit.Identity
open ReferenceRecords
open WeakConstructors (Entry enter wrap)
open ArrayFrom.Closing (self record afterError)
open ReflectAudit (plain)
open ReflectAudit.Order (Pop mark)
open IteratorTransformAudit (publicCall)
open IteratorConstructors (Installed)
open DestructuringAudit (cleanup)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {r : Realm} {h f : Heap} {o id pop err : ObjectId}

def marked (r : Realm) (h : Heap) (o id pop : ObjectId) :=
  h.set o (mark (self r id pop true))

theorem Source.return_pop (s : Source r h o id pop) (entry : Pop r h pop) :
    cleanup (ecmaDispatch r) (record o id true) h (marked r h o id pop) (.ok (some .undefined)) := by
  rw [← run_cleanup (r := r)]
  exact ArrayFrom.Closing.cleanup entry s.live

theorem Source.after_fault (s : Source r h o id pop) (entry : Pop r h pop)
    (free : h.objects err = none) :
    cleanup (ecmaDispatch r) (record o id true) (afterError r h err)
      (marked r (afterError r h err) o id pop) (.ok (some .undefined)) := by
  have ne : o ≠ err := by rintro rfl; rw [s.live] at free; contradiction
  have live : Source r (afterError r h err) o id pop :=
    ⟨s.identity.after (Heap.get_other _ _ _ _ (s.identity.fresh_ne free)),
      (Heap.get_other _ _ _ _ ne).trans s.live⟩
  exact live.return_pop (Entry.after entry (Heap.get_other _ _ _ _ (Entry.fresh_ne entry free)))

/-- The eager methods validate the callback first. The temporary
iterator record has nextMethod=undefined, so no next access is needed
even to call the actual return method. -/
theorem Source.invalid_callback (s : Source r h o id pop) (entry : Pop r h pop)
    (free : h.objects err = none) :
    start (ecmaDispatch r) r (.object o) .undefined h
      (marked r (afterError r h err) o id pop) (.error (.thrown (.object err))) := by
  apply start_error.mpr
  exact .inl ⟨⟨rfl,rfl⟩,err,free,rfl,_,s.after_fault entry free⟩

theorem pop_throws (entry : Pop r h pop) (free : h.objects err = none) (args : List Value) :
    dispatchCall (ecmaDispatch r) (.object pop) .undefined args h (afterError r h err)
      (.error (.thrown (.object err))) := by
  rw [←run_call,run,Entry.call_iff entry,wrap,GlobalAudit.restored]
  let inner := enter h r pop
  exact ⟨afterError r inner err,CollectionAbrupt.expose_error.mpr
    ⟨inner,.fault .typeError,.done,err,free,rfl,rfl⟩,rfl⟩

/-- A borrowed pop throws as an unbound callback, but as return it
creates a length property before giving back a primitive. That second
result cannot replace the original thrown identity. -/
theorem Source.callback_abrupt (s : Source r h o id pop) (entry : Pop r h pop)
    (free : h.objects err = none) (p : Plan α σ) (a : α) (n : Nat) :
    p.walk (ecmaDispatch r) r (record o id true) (.object pop) a n h
      (marked r (afterError r h err) o id pop) (.error (.thrown (.object err))) := by
  apply Plan.terminal.walk
  have first := s.yielded
  refine .inr ⟨h,.null,?_,.inl ⟨_,.thrown (.object err),_,.thrown (.object err),_,
    pop_throws entry free _,⟨rfl,rfl⟩,s.after_fault entry free,rfl⟩⟩
  rw [first]; exact ⟨rfl,rfl⟩

theorem Source.pop_algorithm (s : Source r h o id pop) (entry : Pop r h pop)
    (free : h.objects err = none) (op : Op) (tail : List Value) :
    algorithm (ecmaDispatch r) r op (.object o) (.object pop :: tail) h
      (marked r (afterError r h err) o id pop) (.error (.thrown (.object err))) := by
  cases op with
  | visit mode =>
    change visit _ _ _ _ (.object pop) _ _ _
    rw [visit,fixed_bind (s.started entry)]
    exact s.callback_abrupt entry free _ _ _
  | reduce =>
    change reduce _ _ _ (.object pop) tail[0]? _ _ _
    rw [reduce,fixed_bind (s.started entry)]
    cases tail with
    | nil =>
      rw [List.getElem?_nil]
      have seedOk : seed (ecmaDispatch r) r (record o id true) none h = success (.null,1) h := by
        rw [seed,fixed_bind s.yielded]
      rw [fixed_bind seedOk]
      exact s.callback_abrupt entry free _ _ _
    | cons init _ =>
      change followed (success (init,0)) _ h _ _
      rw [followed_success]
      exact s.callback_abrupt entry free _ _ _

/-- All five installed methods expose the same throw after preserving
the writes from cleanup. Reduce also accepts any optional seed. -/
theorem Source.pop_public (s : Source r h o id pop) (live : Installed r h)
    (entry : Pop r h pop) (free : h.objects err = none) (op : Op) (tail : List Value) :
    let last := marked r (afterError r h err) o id pop
    Runs (ecmaDispatch r) h (publicCall r op.member (.object o) (.object pop :: tail)) last
      (.error (.thrown (.object err))) ∧
    last.objects err = some (errorCell (r.errorProto (.native .typeError))) ∧
    StandardObjects.own last o lengthKey = some (DestructuringAudit.Fresh.data (.number .zero)) := by
  intro last
  have ne : err ≠ o := by rintro rfl; rw [s.live] at free; contradiction
  refine ⟨?_,(Heap.get_other _ _ _ _ ne).trans (Heap.get_set ..),?_⟩
  · obtain ⟨fn,link⟩ := live.methods _ (listed op r)
    apply (public_iff live link).mpr
    let finish := marked r (afterError r (enter h r fn) err) o id pop
    exact ⟨finish,finish,.thrown (.object err),(s.entered fn).pop_algorithm
      (Entry.after entry rfl) free op tail,⟨rfl,rfl⟩,rfl⟩
  · simp only [last,marked,StandardObjects.own,Heap.get_set,Option.bind_some]
    exact ReflectAudit.Order.mark_at _

/-- With the identity function as predicate, every would select false.
The same primitive cleanup result now *does* create a TypeError. -/
theorem Source.every_close_error (s : Source r h o id pop) (live : Installed r h)
    (entry : Pop r h pop) (free : h.objects err = none) :
    Runs (ecmaDispatch r) h (publicCall r (Op.visit .every).member (.object o) [.object id])
      (afterError r (marked r h o id pop) err) (.error (.thrown (.object err))) := by
  obtain ⟨fn,link⟩ := live.methods _ (listed (.visit .every) r)
  apply (public_iff live link).mpr
  let a := enter h r fn
  let b := marked r a o id pop
  have ne : err ≠ o := by rintro rfl; rw [s.live] at free; contradiction
  have space : b.objects err = none := (Heap.get_other _ _ _ _ ne).trans free
  have source := s.entered fn
  refine ⟨b,afterError r b err,.fault .typeError,?_,⟨_,space,rfl,rfl⟩,rfl⟩
  change visit _ _ _ _ (.object id) _ _ _
  rw [visit,fixed_bind (source.started source.identity)]
  apply Plan.terminal.walk
  refine .inr ⟨a,.null,?_,.inr ⟨a,.undefined,.boolean false,?_,rfl,
    .inr ⟨.undefined,source.return_pop (Entry.after entry rfl),by decide,rfl⟩⟩⟩
  · rw [source.yielded]; exact ⟨rfl,rfl⟩
  · rw [identity_call source.identity]; exact ⟨rfl,rfl⟩

end Ecma262.Runtime.IteratorVisitAudit.Identity
