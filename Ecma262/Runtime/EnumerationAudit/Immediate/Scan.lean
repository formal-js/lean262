module

public import Ecma262.Runtime.EnumerationAudit.Immediate.Operations

@[expose] public section

namespace Ecma262.Runtime.Enumeration.Immediate

variable {δ : Dispatch} {r : Realm} {m h final : Heap} {s : ForInIterator} {f : Frontier}
    {id obj : ObjectId} {token : σ}

theorem Holds.after_write {next : ForInIterator} {k : Unit → Program α} (holds : Holds m id s h)
    (run : Runs δ h (Program.bind (writeForIn id next) k) final out) :
    ∃ mid, Holds m id next mid ∧ Runs δ mid (k ()) final out := by
  rcases Conventions.question_iff.mp run with ⟨mid,⟨⟩,first,last⟩|⟨_,first,_⟩
  · exact ⟨_,(holds.write_step first).1,last⟩
  · have := (holds.write_step first).2
    contradiction

theorem reply {model : Heap} {g : Frontier} {result : Option JSString}
    (ordinary : ResultMethods δ) (answer : Answer δ m f model g result)
    (holds : Holds model id s h) (fit : Tracks g s)
    (run : Runs δ h (Program.bind
        (createIterResultObject r ((result.map Value.string).getD .undefined) result.isNone)
        (fun o => Program.done (.inr (.object o) : σ ⊕ Value))) final out) :
    Progress σ r δ id m f final out := by
  rcases Conventions.question_iff.mp run with ⟨_,_,first,last⟩|⟨_,first,_⟩
  · obtain ⟨_,free,rfl,eq⟩ := (create_iff ordinary).mp first
    cases eq; cases last
    exact .stop (.normal answer holds fit free)
  · obtain ⟨_,_,_,bad⟩ := (create_iff ordinary).mp first; contradiction

theorem parent_sound (ordinary : ResultMethods δ) (privateCalls : PrivateAt δ id m s.object)
    (holds : Holds m id s h) (fit : Tracks f s) (here : s.object = some obj)
    (level : s.objectVisited = true) (empty : s.remaining = [])
    (run : Runs δ h (parent r id token s obj) final out) :
    Progress σ r δ id m f final out := by
  have current := fit.current.trans here
  have done := fit.end_level level empty
  simp only [parent,Bind.bind,pure] at run
  rcases Conventions.question_iff.mp run with ⟨_,proto,call,rest⟩|⟨_,call,rfl⟩
  · obtain ⟨_,get,visible,_⟩ := privateCalls .parent here holds call
    obtain ⟨_,installed,tail⟩ := visible.after_write rest
    have move := Process.parent current done get
    have shape := fit.parent empty proto
    cases proto with
    | none =>
      exact reply (result := none) ordinary (.more move (.done rfl rfl fit.ready)) installed shape tail
    | some p =>
      simp only [Option.isNone_some,Bool.false_eq_true,ite_false] at tail
      cases tail
      exact .again (.action move) installed shape
  · obtain ⟨_,bad,visible,_⟩ := privateCalls .parent here holds call
    exact .fail (.abrupt (.failed (.parent current done bad)) visible)

theorem take_sound (ordinary : ResultMethods δ) (privateCalls : PrivateAt δ id m s.object)
    (holds : Holds m id s h) (fit : Tracks f s) (here : s.object = some obj)
    (level : s.objectVisited = true) (head : s.remaining = name :: rest)
    (run : Runs δ h (take r id token s obj name rest) final out) :
    Progress σ r δ id m f final out := by
  have current := fit.current.trans here
  obtain ⟨left,right,pending,reduced⟩ := fit.pop level head
  simp only [take,Bind.bind,pure] at run
  obtain ⟨_,popped,tail⟩ := holds.after_write run
  split at tail
  · rename_i seen
    have old : name ∈ f.visited := by simpa [fit.seen] using seen
    cases tail
    exact .again (.action (.shadowed pending old)) popped reduced
  · rename_i unseen
    have fresh : name ∉ f.visited := by simpa [fit.seen] using unseen
    rcases Conventions.question_iff.mp tail with ⟨_,desc,call,finish⟩|⟨_,call,rfl⟩
    · obtain ⟨_,get,visible,_⟩ := privateCalls (.descriptor name) here popped call
      have move := Process.descriptor current pending fresh get
      cases desc with
      | none =>
        cases finish
        exact .again (.action move) visible reduced
      | some d =>
        simp only at finish
        obtain ⟨_,written,last⟩ := visible.after_write finish
        have marked := reduced.mark name
        cases yes : d.enumerable with
        | false =>
          simp only [yes,Bool.false_eq_true,ite_false] at last
          simp only [Frontier.process,yes,Bool.false_eq_true,ite_false] at move
          cases last
          exact .again (.action move) written marked
        | true =>
          simp only [yes,ite_true] at last
          simp only [Frontier.process,yes,ite_true] at move
          exact reply (result := some name) ordinary
            (.more move (.emit (left := []) (right := f.ready) rfl))
            written {marked with ready := fit.ready} last
    · obtain ⟨_,bad,visible,_⟩ := privateCalls (.descriptor name) here popped call
      exact .fail (.abrupt (.failed (.descriptor current pending fresh bad)) visible)

theorem scan_sound (ordinary : ResultMethods δ) (privateCalls : PrivateAt δ id m s.object)
    (holds : Holds m id s h) (fit : Tracks f s) (here : s.object = some obj)
    (level : s.objectVisited = true)
    (run : Runs δ h (scan r id token s obj) final out) :
    Progress σ r δ id m f final out := by
  unfold scan at run
  cases head : s.remaining with
  | nil => rw [head] at run; exact parent_sound ordinary privateCalls holds fit here level head run
  | cons => rw [head] at run; exact take_sound ordinary privateCalls holds fit here level head run

end Ecma262.Runtime.Enumeration.Immediate
