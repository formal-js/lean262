module

public import Ecma262.Runtime.Tail.Resources

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- Two stacks agree at the running activation and on the inherited
ScriptOrModule query. Contexts below the running one need not agree. -/
structure Agreement (s t : ContextStack) : Prop where
  top : s.head? = t.head?
  active : getActiveScriptOrModule s = getActiveScriptOrModule t

variable {s t : ContextStack} {h f : Heap} {δ : Dispatch}
  {p : Program α} {k : α → Program β} {out : Outcome α}

theorem Agreement.symm (agree : Agreement s t) : Agreement t s :=
  ⟨agree.top.symm,agree.active.symm⟩

theorem Agreement.push (agree : Agreement s t) (frame : ExecutionContext) :
    Agreement (frame :: s) (frame :: t) := by
  refine ⟨rfl,?_⟩
  cases e : frame.origin
  · simpa only [getActiveScriptOrModule,List.findSome?,e] using agree.active
  · simp only [getActiveScriptOrModule,List.findSome?,e]

/-- Keep the closest actual predecessor with a recorded ScriptOrModule.
We do not manufacture a context in a different realm. -/
def inheritedFrame : ContextStack → ContextStack
  | [] => []
  | a :: rest => if a.origin.isSome then [a] else inheritedFrame rest

def compressed : ContextStack → ContextStack
  | [] => []
  | a :: rest => a :: inheritedFrame rest

theorem inherited (s : ContextStack) :
    (inheritedFrame s).length ≤ 1 ∧ (inheritedFrame s).Sublist s ∧
      getActiveScriptOrModule (inheritedFrame s) = getActiveScriptOrModule s := by
  induction s with
  | nil => exact ⟨by decide,.slnil,rfl⟩
  | cons a rest ih =>
    cases e : a.origin with
    | none =>
      simp only [inheritedFrame,e,Option.isSome_none,Bool.false_eq_true,ite_false]
      exact ⟨ih.1,ih.2.1.cons a,by simpa only [getActiveScriptOrModule,List.findSome?,e] using ih.2.2⟩
    | some origin =>
      simp only [inheritedFrame,e,Option.isSome_some,ite_true]
      exact ⟨Nat.le_refl _,(List.nil_sublist _).cons_cons a,
        by simp only [getActiveScriptOrModule,List.findSome?,e]⟩

theorem compressed_spec (s : ContextStack) :
    (compressed s).length ≤ 2 ∧ (compressed s).Sublist s ∧ Agreement s (compressed s) := by
  cases s with
  | nil => exact ⟨by decide,.slnil,rfl,rfl⟩
  | cons a rest =>
    obtain ⟨bound,sub,act⟩ := inherited rest
    refine ⟨Nat.succ_le_succ bound,sub.cons_cons a,rfl,?_⟩
    cases e : a.origin
    · simpa only [compressed,getActiveScriptOrModule,List.findSome?,e] using act.symm
    · simp only [compressed,getActiveScriptOrModule,List.findSome?,e]

/-- The concrete short stack realizes both observations of the original
constant-size summary, for arbitrarily many consecutive tail calls. -/
theorem realizes (c : ExecutionContext) (rest xs : ContextStack) :
    let s := xs.foldl State.replace ⟨c,getActiveScriptOrModule rest⟩
    let short := compressed (logical c rest xs)
    short.length ≤ 2 ∧ short.head? = some s.running ∧ getActiveScriptOrModule short = s.active := by
  obtain ⟨top,act⟩ := compact c rest xs
  obtain ⟨bound,_,eq⟩ := compressed_spec (logical c rest xs)
  exact ⟨bound,eq.top.symm.trans top,eq.active.symm.trans act⟩

/-- A program that restores the incoming stack and replays with exactly
the same completion and non-stack effects when only the suspended tail is
changed. Arbitrary host calls or reflection on the raw stack are not
presumed to satisfy this property. -/
def Stable (p : Program α) : Prop :=
  ∀ ⦃δ : Dispatch⦄ ⦃h f : Heap⦄ ⦃out : Outcome α⦄ ⦃t : ContextStack⦄,
    Agreement h.contexts t → Runs δ h p f out →
      f.contexts = h.contexts ∧ Runs δ {h with contexts := t} p {f with contexts := t} out

theorem Stable.iff (stable : Stable p) (agree : Agreement h.contexts t) :
    Runs δ h p f out ↔ f.contexts = h.contexts ∧
      Runs δ {h with contexts := t} p {f with contexts := t} out := by
  refine ⟨stable agree,?_⟩
  rintro ⟨eq,run⟩
  have back := (stable (h := {h with contexts := t}) agree.symm run).2
  change Runs δ h p {f with contexts := h.contexts} out at back
  rw [←eq] at back
  exact back

theorem Stable.compact_runs (stable : Stable p) :
    Runs δ h p f out ↔ f.contexts = h.contexts ∧
      Runs δ {h with contexts := compressed h.contexts} p
        {f with contexts := compressed h.contexts} out :=
  stable.iff (compressed_spec _).2.2

theorem Stable.bind (first : Stable p) (thenDo : ∀ v, Stable (k v)) : Stable (Program.bind p k) := by
  intro δ h f out t agree steps
  rcases Conventions.question_iff.mp steps with ⟨mid,v,a,b⟩|⟨err,a,rfl⟩
  · obtain ⟨eq,first'⟩ := first agree a
    obtain ⟨last,later⟩ := thenDo v (h := mid) (eq.symm ▸ agree) b
    exact ⟨last.trans eq,first'.bind_normal later⟩
  · obtain ⟨eq,first'⟩ := first agree a
    exact ⟨eq,first'.bind_abrupt⟩

theorem Stable.push (stable : Stable p) (ctx : ExecutionContext) :
    Stable (withContext ctx p) := by
  intro δ h f out t agree steps
  obtain ⟨mid,body,rfl⟩ := GlobalAudit.restored.mp steps
  have moved := (stable (h := {h with contexts := ctx :: h.contexts}) (agree.push ctx) body).2
  exact ⟨rfl,GlobalAudit.restored.mpr ⟨_,moved,rfl⟩⟩

/-- Running the body after any nonempty chain needs at most two old
frames for stable operations. Restoration installs the same released
caller stack, including on the abrupt path. -/
theorem Stable.chain_iff {c x : ExecutionContext} {rest xs : ContextStack}
    (stable : Stable p) (current : h.contexts = c :: rest) :
    Runs δ h (chain p (x :: xs)) f out ↔
      ∃ m, Runs δ {h with contexts := compressed (logical c rest (x :: xs))} p m out ∧
        f = {m with contexts := releaseTop h.contexts} := by
  rw [Resources.chain_iff current]
  have agree := (compressed_spec (logical c rest (x :: xs))).2.2
  constructor
  · rintro ⟨m,body,rfl⟩
    exact ⟨_,(stable (h := {h with contexts := logical c rest (x :: xs)}) agree body).2,rfl⟩
  · rintro ⟨m,body,rfl⟩
    exact ⟨_,(stable (h := {h with contexts := compressed (logical c rest (x :: xs))})
      agree.symm body).2,rfl⟩

end Ecma262.Runtime.Tail.Resources
