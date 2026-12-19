import Ecma262.Runtime.DisposalAudit

namespace Checks.DisposalAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.DisposalAudit
open StackConstructors StackConstructors.Async

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r caller : Realm} {h a b : Heap} {o x y f g : ObjectId}
  {prior later earlier : Value} {opts : ScriptSyntax.Options} {i k j : Nat}

example (body : Completion) :
    disposeResources r [marker,marker,marker] body (some (await r)) =
      (await r .undefined).bind (fun _ => .done body) :=
  sole_await r 2 body

/-- A failed await resumes with a prior exception. A nullish
registration between two immediate throws does not introduce another
await. The exception from the earliest registration is primary. -/
theorem three_errors (dispatch : RegExpInstances.OrdinaryMethods δ)
    (second : Runs δ h (call (.object g) .undefined) a (.error (.thrown later)))
    (fresh : a.objects x = none)
    (first : Runs δ (combined r a x later prior)
      (call (.object f) .undefined) b (.error (.thrown earlier)))
    (free : b.objects y = none) :
    let last := combined r b y earlier (.object x)
    Runs δ h (continuing r [resource none g,marker,resource none f] false normal
        (.error (.thrown prior))) last (.ok (.throw (.object y))) ∧
      ∃ c, last.objects y = some c ∧
        c.base.own (key "error") = some (StandardObjects.Attributes.data {} earlier) ∧
        c.base.own (key "suppressed") = some (StandardObjects.Attributes.data {} (.object x)) := by
  intro last
  have trace : Failures δ r [resource none g,marker,resource none f] false prior h
      true (.object y) last :=
    .failed second fresh (.skip (.failed first free .nil))
  obtain ⟨_,c,live,_,_,_,primary,inner,_⟩ := combine dispatch free r earlier (.object x)
  exact ⟨trace.finish dispatch,c,live,primary,inner⟩

/-- Exercise public lookup, nullish registration, the inherited symbol
alias, admission to the queue, and the oldest-job transition. -/
theorem use_null_then_dispose (installed : Record r h true)
    (found : h.objects o = some (movedStack r true []))
    (promise : PromiseAudit.Installed r h i)
    (clear : RealmStages.Clear ⟨h,k⟩) (free : PromiseAudit.States.vacant h j)
    (fresh : h.suspensions h.nextSuspension = none)
    (ordinary : h.generatorAwaits h.nextSuspension = none)
    (idle : h.contexts = []) (quiet : h.promiseJobs = []) (owner : ScriptOrModule → Realm) :
    let δ := ecmaDispatch caller opts
    let job := markerJob r (k+8)
    let p := (PromiseAudit.States.capAt k).promise
    ∃ use f disposer pending settled,
      Runs δ h (get o (key "use")) h (.ok (.object use)) ∧
      Runs δ h (call (.object use) (.object o) [.null]) f (.ok .null) ∧
      Runs δ f (get o (.sym r.asyncDisposeSymbol)) f (.ok (.object disposer)) ∧
      Runs δ f (call (.object disposer) (.object o)) pending (.ok (.object p)) ∧
      PromiseAudit.States.hasState pending p (.pending [] []) ∧ pending.promiseJobs = [job] ∧
      RunPromiseJob δ owner r pending job settled ∧
      PromiseAudit.States.hasState settled p (.fulfilled .undefined) ∧ settled.promiseJobs = [] := by
  intro δ job p
  let base := movedStack r true []
  let c := base.withStack true {resources := [marker]}
  let f := h.set o c
  have plain : Instances.FreshOrdinary base (r.disposableProto true) :=
    ⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨⟨use,lookup,called⟩,_,disposer,alias,entry⟩ :=
    public_use_nullish (caller := caller) (opts := opts) (host := {}) (policy := none)
      (s := {}) (v := .null) installed found plain rfl rfl rfl rfl (.inl rfl)
  have keep {x : ObjectId} {d : Cell} (live : h.objects x = some d)
      (absent : d.asyncDisposable = none) : f.objects x = some d := by
    have ne : x ≠ o := by
      rintro rfl
      rw [found,Option.some.injEq] at live
      rw [←live] at absent
      cases absent
    exact (Heap.get_other _ _ _ _ ne).trans live
  have same : PromiseAudit.Installed r f i :=
    ⟨keep promise.ctor rfl,keep promise.proto rfl,fun _ _ _ _ mem =>
      keep (promise.methods _ _ _ _ mem) rfl⟩
  obtain ⟨pending,settled,ran,_,state,jobs,step,done,_,_,empty⟩ :=
    marker_disposal (caller := caller) (opts := opts) (n := 0)
      (h := f) (s := {resources := [marker]}) (o := o) (c := c) (j := j)
      entry (Heap.get_set ..) rfl rfl rfl rfl same
        (clear.preserves _ _ c found) free fresh ordinary idle quiet [] owner
  exact ⟨use,f,disposer,pending,settled,lookup,called,alias,ran,state,jobs,step,done,empty⟩

end Checks.DisposalAudit
