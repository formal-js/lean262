module

public import Ecma262.Runtime.EnumerationAudit.Immediate.Scan

@[expose] public section

namespace Ecma262.Runtime.Enumeration.Immediate

variable {δ : Dispatch} {r : Realm} {m h final : Heap} {s : ForInIterator} {f : Frontier}
    {id obj : ObjectId} {token : σ} {p : Policy} {choice : Option (Policy × Bool)}

theorem snapshot_sound (privateCalls : PrivateAt δ id m s.object)
    (holds : Holds m id s h) (fit : Tracks f s) (here : s.object = some obj)
    (run : Runs δ h (snapshot id token s obj p) final out) :
    Progress σ r δ id m f final out := by
  have current := fit.current.trans here
  simp only [snapshot,Bind.bind,pure] at run
  rcases Conventions.question_iff.mp run with ⟨_,keys,call,tail⟩|⟨_,call,rfl⟩
  · obtain ⟨_,get,same,unique⟩ := privateCalls .snapshot here holds call
    obtain ⟨_,updated,last⟩ := same.after_write tail
    cases last
    cases old : s.objectVisited with
    | false =>
      exact .again (.action (.ownKeys current (fit.fresh old).1 get)) updated
        (fit.snapshot old keys p)
    | true =>
      obtain ⟨names,waiting,_⟩ := fit.old old
      have fresh : (p.additions (cursor obj s) (stringKeysOnly keys)).Nodup :=
        (strings_unique unique).filter _
      exact .again (.action (.refresh current waiting get fresh
        (fit.discoveries old waiting keys p))) updated (fit.refresh old waiting keys p)
  · obtain ⟨_,bad,same,_⟩ := privateCalls .snapshot here holds call
    exact .fail (.abrupt (.failed (.keys current bad)) same)

theorem step_sound (ordinary : ResultMethods δ) (privateCalls : PrivateAt δ id m s.object)
    (holds : Holds m id s h) (fit : Tracks f s) (here : s.object = some obj)
    (run : Runs δ h (step r id token s obj choice) final out) :
    Progress σ r δ id m f final out := by
  cases choice with
  | none =>
    cases level : s.objectVisited with
    | true =>
      simp only [step,level,Bool.not_true,Bool.false_eq_true,ite_false] at run
      exact scan_sound ordinary privateCalls holds fit here level run
    | false =>
      apply snapshot_sound (p := {}) (token := token) privateCalls holds fit here
      simp only [snapshot,schedule,level,Bool.false_eq_true,ite_false]
      simp only [step,level,Bool.not_false,ite_true] at run
      exact run
  | some choice =>
    obtain ⟨policy,entering⟩ := choice
    cases level : s.objectVisited with
    | false =>
      simp only [step,level,Bool.not_false,Bool.true_or,ite_true] at run
      exact snapshot_sound (p := policy) (token := token) privateCalls holds fit here run
    | true =>
      cases entering with
      | false =>
        simp only [step,level,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false] at run
        exact scan_sound ordinary privateCalls holds fit here level run
      | true =>
        simp only [step,level,Bool.not_true,Bool.false_or,ite_true] at run
        split at run
        · exact snapshot_sound (p := policy) (token := token) privateCalls holds fit here run
        · change Runs δ h (Program.bind (writeForIn id (schedule policy obj s []))
            (fun _ => Program.done (.inl token : σ ⊕ Value))) final out at run
          obtain ⟨_,updated,last⟩ := holds.after_write run
          cases last
          exact .again .same updated (fit.shuffle level policy)

theorem loop_sound (ordinary : ResultMethods δ) (privateCalls : PrivateAt δ id m s.object)
    (holds : Holds m id s h) (fit : Tracks f s)
    (run : Runs δ h (loop r id token choice) final out) :
    Progress σ r δ id m f final out := by
  obtain ⟨_,live,slot⟩ := holds.slot
  simp only [loop,Bind.bind,read_at live,EnvironmentRecords.required_iff,slot,Option.some.injEq,
    exists_eq_left'] at run
  cases here : s.object with
  | none => rw [here] at run; exact False.elim (EnvironmentRecords.no_required run)
  | some obj =>
    rw [here] at run
    exact step_sound ordinary privateCalls holds fit here run

theorem PrivateFrom.initial (privateCalls : PrivateFrom δ id m f) (fit : Tracks f s) :
    PrivateAt δ id m s.object := by
  rw [← fit.current]; exact privateCalls .start

theorem repeat_sound (ordinary : ResultMethods δ) (privateCalls : PrivateFrom δ id m f)
    (holds : Holds m id s h) (fit : Tracks f s)
    (mode : σ → Option (Policy × Bool))
    (run : Runs δ h (Program.repeatFrom start (fun t => loop r id token (mode t))) final out) :
    Conclusion r δ id m f final out := by
  have steps := Conventions.repeat_iff.mp run
  let motive : Heap → σ → Heap → Outcome Value → Prop :=
    fun before _ later result => ∀ {model state front}, Holds model id state before →
      Tracks front state → PrivateFrom δ id model front → Conclusion r δ id model front later result
  suffices next : motive h start final out from next holds fit privateCalls
  refine EnvironmentRecords.iterate motive ?_ ?_ ?_ steps
  · intro _ _ _ _ step _ _ _ current matchState hidden
    cases loop_sound ordinary (hidden.initial matchState) current matchState step with
    | stop answer => exact answer
  · intro _ _ _ _ step _ _ _ current matchState hidden
    cases loop_sound ordinary (hidden.initial matchState) current matchState step with
    | fail answer => exact answer
  · intro _ _ _ _ _ _ step ih _ _ _ current matchState hidden
    cases loop_sound ordinary (hidden.initial matchState) current matchState step with
    | again move live matching => exact (ih live matching (hidden.after move)).prepend move

theorem sound (ordinary : ResultMethods δ) (privateCalls : PrivateFrom δ id m f)
    (holds : Holds m id s h) (fit : Tracks f s)
    (run : Immediate r δ id h final out) : Conclusion r δ id m f final out := by
  rcases run with run|⟨policy,immediate,run⟩
  · rw [reference_eq] at run
    exact repeat_sound ordinary privateCalls holds fit (token := ()) (fun _ => none) run
  · simp only [next,immediate] at run
    exact repeat_sound ordinary privateCalls holds fit (token := false)
      (fun t => some (policy,t)) run

end Ecma262.Runtime.Enumeration.Immediate
