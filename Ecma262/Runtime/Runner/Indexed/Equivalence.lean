module

public import Ecma262.Runtime.Runner.Core
public import Ecma262.Runtime.Runner.Indexed

@[expose] public section

namespace Ecma262.Runtime.Runner.Indexed
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {δ : Dispatch} {run : Searcher δ} {h : Heap} {t : Tables}
    {rel : Heap → Outcome α → Prop}

def forget (a : Find rel) : Search rel := a.map Checked.toAnswer

theorem pack_same (a : Answer rel) (ok : Valid t a.heap) :
    (pack a t ok).toAnswer = a := by
  cases a
  simp only [pack]
  congr 1
  exact ok.same

def Stable (run : Searcher δ) : Prop :=
  ∀ {α : Type} (s : Supply) (h : Heap) (p : Program α) t (ok : Valid t h),
    forget (run s h p t ok) = plain run s h p

theorem select_eq (frames : Frames δ) (ok : Valid t h) (o : ObjectId) (c : Cell)
    (found : h.objects o = some c) (m : Method α) :
    (frames.resolve h.contexts o (entry ok o c found).val m).val = δ.body h.contexts o c m := by
  rw [(frames.resolve ..).property,(entry ok o c found).property]

theorem step_eq (frames : Frames δ) (stable : Stable run) (fuel : Nat)
    (s : Supply) (cmd : Command α) (ok : Valid t h) :
    forget (step δ frames run fuel s h t ok cmd) =
      Segment.dispatch δ frames (plain run) fuel s h cmd := by
  unfold step
  split
  · simp only [Segment.dispatch,command]
    split
    · split
      · rfl
      · rename_i absent _ hit; cases absent.symm.trans hit
    · split
      · split
        · rename_i hit _ absent; cases hit.symm.trans absent
        · rename_i o m c fst _ _ snd
          cases fst.symm.trans snd
          split
          · rfl
          · rename_i bad _ hit; cases bad.symm.trans ((select_eq frames ok o c fst m).trans hit)
      · split
        · rename_i hit _ _ absent; cases hit.symm.trans absent
        · rename_i o m c fst p body _ snd
          cases fst.symm.trans snd
          split
          · rename_i absent; cases body.symm.trans ((select_eq frames ok o c fst m).trans absent)
          · rename_i result hit; cases body.symm.trans ((select_eq frames ok o c fst m).trans hit)
            let v := entry ok o c fst
            have valid := ok.remembered o v.val (by rw [v.property]; exact fst)
            rw [← stable s h p _ valid]
            dsimp only
            cases run s h p _ valid <;> rfl
  · simp only [Segment.dispatch,command]
    split <;> split <;> try rfl
    · rename_i p fst _ snd
      cases fst.symm.trans snd
      rw [← stable s h p t ok]
      dsimp only
      cases run s h p t ok <;> rfl
    · rename_i hit absent; cases hit.symm.trans absent
    · rename_i absent _ hit; cases absent.symm.trans hit
  · rename_i req
    simp only [Segment.dispatch,command]
    rw [← stable s h (δ.host.ensureCompile req) t ok]
    dsimp only
    cases run s h (δ.host.ensureCompile req) t ok with
    | error => rfl
    | ok a =>
      simp only [forget,Bind.bind,Except.bind,Except.map]
      by_cases valid : Host.normalOrThrow a.result = true <;> simp only [valid, dite_true] <;> rfl
  · rename_i g input
    simp only [Segment.dispatch,Segment.drive]
    cases Segment.driveTracked δ frames (plain run) fuel s h g input with
    | error => rfl
    | ok a => exact congrArg Except.ok (pack_same a.toAnswer _)
  · cases Segment.dispatch δ frames (plain run) fuel s h cmd with
    | error => rfl
    | ok a =>
      simp only [Bind.bind,Except.bind]
      split
      · exact congrArg Except.ok (pack_same a _)
      · rfl

theorem iterations_eq (stable : Stable run) (body : σ → Program (σ ⊕ β))
    (n : Nat) (s : Supply) (state : σ) (ok : Valid t h) :
    forget (iterations δ run body n s h state t ok) =
      Runner.iterations δ (plain run) body n s h state := by
  induction n generalizing s state t h with
  | zero => rfl
  | succ n ih =>
    rw [iterations,Runner.iterations,← stable s h (body state) t ok]
    dsimp only
    cases run s h (body state) t ok with
    | error => rfl
    | ok a =>
      rcases a with ⟨⟨mid,(_ | (_ | _)),ns,proof⟩,tables,valid⟩ <;> try rfl
      rename_i more
      simp only [forget,Except.map,Bind.bind,Except.bind]
      rw [← ih ns more valid]
      cases iterations δ run body n ns mid more tables valid <;> rfl

theorem agrees (δ : Dispatch) (frames : Frames δ) (fuel : Nat) :
    ∀ {α : Type} (s : Supply) (h : Heap) (p : Program α) t (ok : Valid t h),
      forget (search δ frames fuel s h p t ok) = reference δ frames fuel s h p := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    have eq : @plain δ (search δ frames fuel) = @reference δ frames fuel := by
      funext α s h p
      exact ih s h p (initial h) (start h)
    have stable : Stable (search δ frames fuel) := by
      intro α s h p t ok
      rw [eq]
      exact ih s h p t ok
    intro α s h p t ok
    cases p with
    | endWith => rfl
    | step cmd next =>
      rw [search,reference,← eq,← step_eq frames stable fuel s cmd ok]
      cases step δ frames (search δ frames fuel) fuel s h t ok cmd with
      | error => rfl
      | ok a =>
        simp only [forget,Except.map,Bind.bind,Except.bind]
        rw [← stable a.next a.heap (next a.result) a.tables a.indexed]
        dsimp only
        cases search δ frames fuel a.next a.heap (next a.result) a.tables a.indexed <;> rfl
    | loop state body next =>
      rw [search,reference,← eq,← iterations_eq stable body (fuel+1) s state ok]
      cases iterations δ (search δ frames fuel) body (fuel+1) s h state t ok with
      | error => rfl
      | ok a =>
        simp only [forget,Except.map,Bind.bind,Except.bind]
        rw [← stable a.next a.heap (next a.result) a.tables a.indexed]
        dsimp only
        cases search δ frames fuel a.next a.heap (next a.result) a.tables a.indexed <;> rfl
    | saveGenerator g ctx task next =>
      rw [search,reference,← eq]
      split <;> split <;> try rfl
      · let mid := h.storeFrame g (some ⟨ctx,fun _ => task⟩)
        let saved := t.store g (some ⟨ctx,fun _ => task⟩)
        have valid : Valid saved mid := ok.store g _
        rw [← stable s mid (next (.ok ())) saved valid]
        dsimp only
        cases search δ frames fuel s mid (next (.ok ())) saved valid <;> rfl
      · rename_i absent _ hit; cases absent.symm.trans hit
      · rename_i _ hit absent; cases hit.symm.trans absent
    | startAsync ctx cap task next =>
      rw [search,reference,← eq]
      cases Segment.start δ frames (plain (search δ frames fuel)) fuel s h ctx cap task with
      | error => rfl
      | ok a =>
        simp only [Bind.bind,Except.bind]
        unfold plain
        dsimp only
        cases search δ frames fuel a.next a.heap (next (.ok ())) (initial a.heap) (start a.heap) <;> rfl

theorem identical (δ : Dispatch) (frames : Frames δ) (fuel : Nat) :
    @evaluateWith δ frames fuel = @reference δ frames fuel := by
  funext α s h p
  exact agrees δ frames fuel s h p _ (start h)

end Ecma262.Runtime.Runner.Indexed
