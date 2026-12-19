module

public import Ecma262.Runtime.Tail.Resources.ForwardingDispatch

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Forwarding
open WeakConstructors (active enter)
open Effects (Target Mode pushed push)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {a b : Site} {more : List Site} {x : Target} {h f : Heap} {δ : Dispatch}
  {c : Cell} {out : Outcome Value} {mode : Mode} {xs : ContextStack}

theorem current (top : h.contexts = a.frame :: xs)
    (found : h.objects x.fn = some c) (yes : c.callable = true) :
    Exact δ h (hop (x.via a.fn)) h (.inl x) := by
  have same : enter (stacked h xs) a.realm a.fn = h := by
    change stacked h (a.frame :: xs) = h
    rw [← top]
    rfl
  have go := hop_exact (h := stacked h xs) (δ := δ) a x found yes
  rw [same] at go
  exact go

theorem transfer (top : h.contexts = a.frame :: xs) (ready : Ready h (b :: more) x) :
    Exact δ h (step mode (a.realm,around x (a :: b :: more))) (pushed mode b.frame h)
      (.inl (b.realm,around x (b :: more))) := by
  obtain ⟨c,live,realm,tag,yes,_⟩ := ready.head.live
  have own : owner c = some b.realm := by simp [owner,tag,realm]
  have go := current (δ := δ) (x := around x (b :: more)) top live yes
  have add : Exact δ h (push mode b.frame) (pushed mode b.frame h) () := fun _ _ =>
    Effects.push_iff _ _
  intro last answer
  change Runs δ h (step mode (a.realm,(around x (b :: more)).via a.fn)) last answer ↔ _
  simp only [step,Bind.bind,ProxyAudit.exact_bind go]
  have found : h.objects (around x (b :: more)).fn = some c := live
  rw [CollectionKeys.Methods.read_at found,own]
  change Runs δ h (Program.bind (push mode b.frame) _) last answer ↔ _
  rw [ProxyAudit.exact_bind add]
  exact ArrayInstances.done_iff

theorem last (top : h.contexts = a.frame :: xs) (final : endTarget h x)
    {res : Outcome ((Realm × Target) ⊕ Value)} :
    Runs δ h (step mode (a.realm,x.via a.fn)) f res ↔
      Runs δ h (Program.bind (exposeThrow a.realm x.invoke) fun v => .done (.inr v)) f res := by
  obtain ⟨c,found,yes,own⟩ := final
  have go := current (δ := δ) top found yes
  simp only [step,Bind.bind,ProxyAudit.exact_bind go,CollectionKeys.Methods.read_at found,own]
  rfl

theorem last_loop (top : h.contexts = a.frame :: xs) (final : endTarget h x) :
    Repeats δ h (a.realm,x.via a.fn) (step mode) f out ↔
      Runs δ h (exposeThrow a.realm x.invoke) f out := by
  constructor
  · intro work
    cases work with
    | stop stop =>
      rcases Conventions.question_iff.mp ((last top final).mp stop) with ⟨_,_,ok,d⟩|⟨_,_,bad⟩
      · cases d; exact ok
      · contradiction
    | abrupt stop =>
      rcases Conventions.question_iff.mp ((last top final).mp stop) with ⟨_,_,_,d⟩|⟨_,err,eq⟩
      · cases d
      · cases eq; exact err
    | more first =>
      rcases Conventions.question_iff.mp ((last top final).mp first) with ⟨_,_,_,d⟩|⟨_,_,bad⟩
      · cases d
      · contradiction
  · intro work
    cases out with
    | ok => exact .stop ((last top final).mpr (work.bind_normal .done))
    | error => exact .abrupt ((last top final).mpr work.bind_abrupt)

theorem next_loop (top : h.contexts = a.frame :: xs) (ready : Ready h (b :: more) x) :
    Repeats δ h (a.realm,around x (a :: b :: more)) (step mode) f out ↔
      Repeats δ (pushed mode b.frame h) (b.realm,around x (b :: more)) (step mode) f out := by
  have go := transfer (δ := δ) (mode := mode) top ready
  constructor
  · intro work
    cases work with
    | stop stop => cases ((go _ _).mp stop).2
    | abrupt stop => cases ((go _ _).mp stop).2
    | more first rest =>
      obtain ⟨rfl,eq⟩ := (go _ _).mp first
      cases eq
      exact rest
  · exact fun rest => .more ((go _ _).mpr ⟨rfl,rfl⟩) rest

theorem keep_frame (mode : Mode) (a : Site) (ys : ContextStack) :
    ∃ xs, mode.keep (a.frame :: ys) = a.frame :: xs := by
  cases mode
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem iterate (top : h.contexts = a.frame :: xs) (ready : Ready h more x) :
    Repeats δ h (a.realm,around x (a :: more)) (step mode) f out ↔
    Runs δ (stacked h (frames mode h.contexts more))
      (exposeThrow (lastRealm a.realm more) x.invoke) f out := by
  induction more generalizing h a xs with
  | nil => exact last_loop top ready.final
  | cons b more ih =>
    rw [next_loop top ready]
    obtain ⟨ys,e⟩ := keep_frame mode b h.contexts
    exact ih (h := pushed mode b.frame h) e (ready.tail.stack _)

/-- Exact normalization of the compact loop, without a hypothesis on
what the terminal method does after dispatch. -/
theorem loop (ready : Ready h (a :: more) x) :
    Runs δ h (run mode (around x (a :: more))) f out ↔
    saved δ h.contexts (stacked h (frames mode h.contexts (a :: more)))
      (exposeThrow (lastRealm a.realm more) x.invoke) f out := by
  obtain ⟨c,seen,own⟩ := Site.visible ready.head
  have found : h.objects (around x (a :: more)).fn = some c := seen
  simp only [run,Bind.bind,CollectionKeys.Methods.read_at found,own,GlobalAudit.restored,saved]
  apply exists_congr
  intro mid
  apply and_congr_left
  intro _
  obtain ⟨ys,e⟩ := keep_frame mode a h.contexts
  let short := stacked h (mode.keep (a.frame :: h.contexts))
  have core := iterate (δ := δ) (f := mid) (out := out) (mode := mode) (h := short)
    (a := a) e (ready.tail.stack _)
  constructor
  · intro w
    cases w with
    | step get more =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence get
      cases more with
      | step put tail =>
        obtain ⟨rfl,rfl⟩ := HostLayer.startup put
        exact core.mp (Conventions.repeat_iff.mp tail)
  · intro term
    exact .step .contexts (.step .replaceContexts (Conventions.repeat_iff.mpr (core.mpr term)))

end Ecma262.Runtime.Tail.Resources.Forwarding
