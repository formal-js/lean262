module

public import Ecma262.Runtime.Tail.Resources.ForwardingRoundTrip

@[expose] public section

/-! Exact checkpoints for the mixed-realm chain. The prefix just reached
is quantified by splitting the list of sites. It is not an input to the
optimized program. The residual equivalence ties each checkpoint to the
very same loop, independently of termination, errors or fresh choices. -/
namespace Ecma262.Runtime.Tail.Resources.Forwarding
open Effects (Target Mode)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {δ : Dispatch} {h f : Heap} {mode : Mode} {x : Target}
  {a b : Site} {prior rest : List Site} {out : Outcome Value}

theorem frames_append (mode : Mode) (xs : ContextStack) (left right : List Site) :
    frames mode xs (left ++ right) = frames mode (frames mode xs left) right := by
  induction left generalizing xs with
  | nil => rfl
  | cons a more ih => exact ih _

theorem at_frame (a : Site) (mode : Mode) (xs : ContextStack) (left : List Site) :
    ∃ ys, frames mode xs (left ++ [a]) = a.frame :: ys := by
  rw [frames_append]
  exact keep_frame mode a _

theorem last_append (r : Realm) (left : List Site) (a : Site) (rest : List Site) :
    lastRealm r (left ++ a :: rest) = lastRealm a.realm rest := by
  induction left generalizing r with
  | nil => rfl
  | cons _ _ ih => exact ih _

def stage (mode : Mode) (h : Heap) (left : List Site) (a : Site) :=
  stacked h (frames mode h.contexts (left ++ [a]))

theorem tail_ready (ready : Ready h (prior ++ a :: rest) x) :
    Ready (stage mode h prior a) rest x := by
  have seen : Ready h rest x := ⟨fun y m => ready.calls y (by simp [m]),ready.final⟩
  exact seen.stack _

/-- A literal execution of the next loop step at an arbitrary, reachable
forwarding site. All of the selected realm, receiver and arguments are
fixed by the cells and the initial call. -/
theorem checkpoint (ready : Ready h (prior ++ a :: b :: rest) x) :
    TemplateAudit.Exact δ (stage mode h prior a)
      (step mode (a.realm,around x (a :: b :: rest)))
      (stage mode h (prior ++ [a]) b) (.inl (b.realm,around x (b :: rest))) := by
  obtain ⟨_,top⟩ := at_frame a mode h.contexts prior
  unfold stage
  rw [frames_append mode h.contexts (prior ++ [a]) [b]]
  exact transfer (h := stage mode h prior a) top (tail_ready ready)

/-- The suffix starting at this site gives the exact finite derivations
of the entire call after restoring its original caller. -/
theorem residual (ready : Ready h (prior ++ a :: rest) x) :
    Runs δ h (run mode (around x (prior ++ a :: rest))) f out ↔
    ∃ mid, Repeats δ (stage mode h prior a) (a.realm,around x (a :: rest))
      (step mode) mid out ∧ f = stacked mid h.contexts := by
  obtain ⟨_,top⟩ := at_frame a mode h.contexts prior
  have suffix := tail_ready (mode := mode) ready
  have move (mid : Heap) := iterate (δ := δ) (f := mid) (out := out)
    (mode := mode) (a := a) (h := stage mode h prior a) top suffix
  simp only [move]
  cases prior with
  | nil => exact loop ready
  | cons b left =>
    simp only [List.cons_append] at ready ⊢
    rw [loop ready,last_append]
    simp only [saved,stage,frames_append,frames,stacked]

theorem heights (h : Heap) (prior : List Site) (a : Site) :
    let full := stage .growing h prior a
    let small := stage .bounded h prior a
    full.contexts.length = h.contexts.length + prior.length + 1 ∧
    small.contexts.length ≤ 2 ∧ small.contexts.head? = some a.frame ∧
    small.contexts.Sublist full.contexts ∧ Agreement full.contexts small.contexts ∧
    getActiveScriptOrModule small.contexts = getActiveScriptOrModule h.contexts := by
  obtain ⟨b,more,eq⟩ : ∃ b more, prior ++ [a] = b :: more := by
    cases prior <;> exact ⟨_,_,rfl⟩
  have agree := frames_agree h.contexts b more
  rw [←eq] at agree
  obtain ⟨ys,header⟩ := at_frame a .bounded h.contexts prior
  refine ⟨?_,agree.1,?_,agree.2.1,agree.2.2,inherited_source _ _ _⟩
  · change (frames .growing h.contexts (prior ++ [a])).length = _
    rw [logical_frames]
    simp
    omega
  · exact congrArg List.head? header

/-- The built-in method and the resumed generator add one actual context
each. This count is independent of the length of the forwarding history
and of any contexts suspended below it. Internal calls made later by the
resumed body are outside this entry bound. -/
theorem generator_depth (h : Heap) (prior : List Site) (a : Site)
    (r : Realm) (fn : ObjectId) (d : Resume) :
    let entered (m : Mode) := WeakConstructors.enter (stage m h prior a) r fn
    let drive (m : Mode) := d.start (entered m)
    (entered .bounded).contexts.length ≤ 3 ∧ (drive .bounded).contexts.length ≤ 4 ∧
    (drive .growing).contexts.length = h.contexts.length + prior.length + 3 ∧
    Agreement (drive .growing).contexts (drive .bounded).contexts ∧
    (drive .bounded).generators d.g = none := by
  obtain ⟨full,bound,_,_,eq,_⟩ := heights h prior a
  exact ⟨Nat.succ_le_succ bound,Nat.succ_le_succ (Nat.succ_le_succ bound),
    congrArg (fun n => n+2) full,(eq.push _).push _,
    by simp [Resume.start,Heap.beginGenerator,Heap.storeFrame]⟩

end Ecma262.Runtime.Tail.Resources.Forwarding
