module

public import Ecma262.Runtime.InvariantAudit.CallableRuns

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Callable
open Invariants
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f : Heap} {o : ObjectId}
  {c : Cell} {m : Method α} {r home : Realm} {host : Host} {sort : Option Sort.Policy}
  {δ : Dispatch} {seen : Ledger}

variable {x : α}

/-- Exact observable own properties and prototype of either kind of cell. -/
theorem report (kind : Kind opts c) (shared : Common m)
    (live : h.objects o = some c) (read : ordinaryBody o c m = some (.done x)) (y : α) :
    reports (engine r opts host sort) h o m y ↔ x = y := by
  have body := (kind.common (r := r) (host := host) (sort := sort) (fn := o)
    shared h.contexts).trans read
  constructor
  · rintro ⟨_,run⟩
    cases run with
    | step cmd done =>
      cases done
      cases cmd with
      | invoke found method result =>
        rw [live] at found
        cases found
        rw [body] at method
        cases method
        cases result
        rfl
  rintro rfl
  exact ⟨h,.step (.invoke live body .done) .done⟩

theorem observable (kind : Kind opts c) (live : h.objects o = some c) (k : Key) :
    observableOwn (engine r opts host sort) h o k ↔ (c.base.own k).isSome = true := by
  unfold observableOwn
  simp only [report (m := .own k) (x := c.base.own k) kind True.intro live rfl,Option.isSome_iff_exists]

theorem absent_iff (kind : Kind opts c) (live : h.objects o = some c) (k : Key) :
    absent (engine r opts host sort) h o k ↔ c.base.own k = none := by
  unfold absent
  rw [report (m := .own k) (x := c.base.own k) kind True.intro live rfl,observable kind live]
  cases c.base.own k <;> simp

theorem normal_result (clean : Clean c.base) (ans : Answer h f o c m x) : normalResult f m x := by
  cases m <;> try trivial
  case own k =>
    cases x with
    | none => trivial
    | some p => exact clean_populated _ (clean _ _ ans.2.symm)

theorem closed_result (kind : Kind opts c) (live : h.objects o = some c)
    (closed : c.base.extensible = false) (ans : Answer h f o c m x) :
    closedResult (engine r opts host sort) h f o m x := by
  cases m <;> try trivial
  case setProto t =>
    cases x with
    | false => trivial
    | true =>
      intro actual yes
      have got := (report (m := .getProto) (x := c.base.prototype) kind True.intro live rfl _).mp yes
      exact got.symm.trans (ans closed rfl)
  case defineOwn k d =>
    cases x with
    | false => trivial
    | true =>
      intro miss
      have no := no_define closed ((absent_iff kind live _).mp miss) d
      exact Bool.noConfusion (ans.trans no)
  case ownKeys =>
    obtain ⟨rfl,rfl⟩ := ans
    intro j
    exact (ordinaryKeysDomain c.base j).trans (observable kind live j).symm

theorem retain (ledger : Tracked P seen h) (move : Move opts P h f) : Tracked P seen f := by
  intro t
  rcases ledger t with init|⟨region,u,live,rec⟩
  · exact .inl init
  obtain ⟨_,next,pres⟩ := move.existing _ _ live
  exact .inr ⟨region,_,next,rec.move pres⟩

theorem learn (inside : P o) (ledger : Tracked P seen h) (found : h.objects o = some c)
    (move : Move opts P h f) (answer : Answer h f o c m x) :
    Tracked P (Invariants.advance seen (normal o m x)) f := by
  intro t
  by_cases e : t = o
  · subst t
    obtain ⟨_,live,pres⟩ := move.existing _ _ found
    refine .inr ⟨inside,_,live,?_⟩
    simp only [normal,Invariants.advance,↓reduceIte]
    exact (ledger.live found).learn answer found live pres
  rw [normal,skip_other _ _ _ e]
  exact retain ledger move t

/-- Require body effects only for calls and constructions. Essential
property methods are certified directly, including inherited writes. -/
def Scoped (P : ObjectId → Prop) (δ : Dispatch) (step : Invocation) : Prop :=
  match step.event with
  | .answer i method _ => P i ∧ valid method ∧ Local P method ∧
    (¬Common method → Permit P δ step.before i method)

structure Checked (opts : ScriptSyntax.Options) (P : ObjectId → Prop)
    (δ : Dispatch) (seen : Ledger) (step : Invocation) : Prop where
  move : Move opts P step.before step.after
  accept : accepts seen step.event = true
  suggest : suggested seen step.event = true
  bound : boundary δ seen step
  known : Tracked P (advance seen step.event) step.after
  earlier : ∀ i u k, step.before.objects i = some u → u.base.extensible = false →
    u.base.own k = none → missingOK i k step.event

private theorem same (seen : Ledger) (no : ¬Common m) (out : Outcome α) :
    advance seen (.answer o m out) = seen := by
  cases out with
  | error => rfl
  | ok =>
    funext i
    simp only [advance]
    split
    · subst i;cases m <;> first | exact (no True.intro).elim | rfl
    rfl

private theorem checked_call {out : Outcome α}
    (live : h.objects o = some c) (kind : Kind opts c) (available : hasMethod c m = true)
    (ledger : Tracked P seen h) (no : ¬Common m) (move : Move opts P h f) (ok : Published out) :
    Checked opts P δ seen ⟨h,f,.answer o m out⟩ := by
  have tracked : Tracked P (advance seen (.answer o m out)) f := by
    rw [same seen no]
    exact retain ledger move
  refine ⟨move,?_,?_,⟨⟨_,live,available,kind.calls⟩,?_⟩,tracked,?_⟩
  all_goals
    cases m <;> try exact (no True.intro).elim
  all_goals
    cases out with
    | ok =>
      first | exact True.intro | exact ⟨True.intro,fun _ => True.intro⟩ | rfl
            | exact fun _ _ _ _ _ _ => True.intro
            | simp [accepts,History.accepts,History.normalOK,essential,List.all_eq_true,respectsProperty]
    | error e =>
      cases e <;> first | contradiction | exact True.intro | rfl
                        | exact fun _ _ _ _ _ _ => True.intro

theorem checked (step : Invocation) (run : realized r (engine r opts host sort) step)
    (scope : Scoped P (engine r opts host sort) step) (z : Zone opts P step.before)
    (ledger : Tracked P seen step.before) :
    Checked opts P (engine r opts host sort) seen step := by
  obtain ⟨before,after,ev⟩ := step
  cases ev with
  | answer i method result =>
    obtain ⟨ess,⟨u,found,has⟩,exec⟩ := run.1
    obtain ⟨mem,legal,localOK,permit⟩ := scope
    obtain ⟨kind,clean,_⟩ := z.atObject mem found
    by_cases shared : Common method
    · obtain ⟨effects,x,rfl,ans⟩ := exposed z mem found shared legal localOK exec
      have move := effects.move z
      refine ⟨move,classified (ledger.live found) ess ans,
        follows_suggestion seen (ledger.live found) ans,
        ⟨⟨_,found,has,kind.calls⟩,normal_result clean ans,?_⟩,
        learn mem ledger found move ans,?_⟩
      · exact fun closed => closed_result kind found ((ledger.live found).closed closed) ans
      exact fun _ _ _ live closed miss => missing live closed miss found ans
    obtain ⟨effects,published⟩ := invoke_safe (permit shared) exec
    exact checked_call found kind has ledger shared (effects.move z) published

end Ecma262.Runtime.InvariantAudit.Callable
