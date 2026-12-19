module

public import Ecma262.Runtime.InvariantAudit.InheritedAnswers

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.InvariantAudit.Inherited
open Invariants Callable
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {P : ObjectId → Prop} {opts : ScriptSyntax.Options} {h f g : Heap} {o : ObjectId}
  {c : Cell} {m : Method α} {r home : Realm} {host : Host} {sort : Option Sort.Policy}
  {δ : Dispatch} {seen : Ledger} {k : Key} {p : Property} {d : Descriptor}
open TemplateAudit (Exact)
variable {i : ObjectId} {result : Option Property}
local notation "D" => engine r opts host sort

/-- Method-specific input restrictions. The history's own wellTyped
field supplies descriptor validity and the constructor-argument sort.
No global condition on parents or the heap outside P is imposed. -/
def Scope (P : ObjectId → Prop) (δ : Dispatch) (step : Invocation) : Prop :=
  match step.event with
  | .answer i method _ => P i ∧ Lookup δ step.before i method ∧
      (¬Common method → Permit P δ step.before i method)

structure Checked (P : ObjectId → Prop) (δ : Dispatch) (seen : Ledger) (step : Invocation) : Prop where
  change : Change step.before step.after
  accept : accepts seen step.event = true
  suggest : suggested seen step.event = true
  bound : boundary δ seen step
  known : Tracked P (advance seen step.event) step.after
  earlier : ∀ i u k, step.before.objects i = some u → u.base.extensible = false →
    u.base.own k = none → missingOK i k step.event

theorem Change.retain (move : Change h f) (ledger : Tracked P seen h) : Tracked P seen f := by
  intro t
  rcases ledger t with init|⟨region,u,live,rec⟩
  · exact .inl init
  obtain ⟨_,next,pres,_⟩ := move _ _ live
  exact .inr ⟨region,_,next,rec.move pres⟩

theorem Change.learn (move : Change h f) (inside : P o)
    (ledger : Tracked P seen h) (found : h.objects o = some c) (answer : Answer h f o c m x) :
    Tracked P (advance seen (normal o m x)) f := by
  intro t
  by_cases e : t = o
  · subst t
    obtain ⟨_,live,pres,_⟩ := move _ _ found
    refine .inr ⟨inside,_,live,?_⟩
    simp only [normal,advance,↓reduceIte]
    exact (ledger.live found).learn answer found live pres
  rw [normal,skip_other _ _ _ e]
  exact move.retain ledger t

private theorem checked_call {out : Outcome α} (live : h.objects o = some c)
    (kind : Callable.Kind opts c) (available : hasMethod c m = true)
    (ledger : Tracked P seen h) (no : ¬Common m) (move : Change h f) (ok : Published out) :
    Checked P δ seen ⟨h,f,.answer o m out⟩ := by
  have eq : advance seen (.answer o m out) = seen := by
    cases out with
    | error => rfl
    | ok =>
      funext i
      simp only [advance]
      split
      · subst i;cases m <;> first | exact (no True.intro).elim | rfl
      rfl
  refine ⟨move,?_,?_,⟨⟨_,live,available,kind.calls⟩,?_⟩,?_,?_⟩
  · cases m <;> try exact (no True.intro).elim
    all_goals
      cases out with
      | ok => simp [accepts,History.accepts,History.normalOK,essential,List.all_eq_true,respectsProperty]
      | error e => cases e <;> first | contradiction | rfl
  · cases m <;> first | exact (no True.intro).elim | rfl
  · cases m <;> try exact (no True.intro).elim
    all_goals
      cases out with
      | ok => exact ⟨True.intro,fun _ => True.intro⟩
      | error e => cases e <;> first | contradiction | trivial
  · rw [eq];exact move.retain ledger
  intro _ _ _ _ _ _
  cases m <;> first | exact (no True.intro).elim | trivial

theorem checked (step : Invocation) (run : realized r D step)
    (scope : Scope P D step) (z : Targets opts P step.before)
    (ledger : Tracked P seen step.before) : Checked P D seen step := by
  obtain ⟨before,after,ev⟩ := step
  cases ev with
  | answer i method result =>
    obtain ⟨ess,⟨u,found,has⟩,exec⟩ := run.1
    obtain ⟨mem,lookup,permit⟩ := scope
    obtain ⟨kind,full⟩ := z.atObject mem found
    by_cases shared : Common method
    · have actual : OrdinaryAt D before i u := .of_kind found kind
      obtain ⟨move,x,rfl,ans⟩ := Inherited.exposed actual shared ess run.2 lookup exec
      refine ⟨move,classified (ledger.live found) ess ans,
        follows_suggestion seen (ledger.live found) ans,
        ⟨⟨_,found,has,kind.calls⟩,Inherited.normal_result full ans,?_⟩,
        move.learn mem ledger found ans,?_⟩
      · exact fun closed => Callable.closed_result kind found ((ledger.live found).closed closed) ans
      exact fun _ _ _ live closed miss => missing live closed miss found ans
    obtain ⟨effects,published⟩ := invoke_safe (permit shared) exec
    exact checked_call found kind has ledger shared (.of_effects effects) published

/-- The persistent-absence condition includes keys never explicitly
queried. The final-state result retains function slots, including
callability, and all the frozen observations still constrain the heap. -/
structure Result (δ : Dispatch) (seen : Ledger) (h : Heap) (trace : List Invocation) (f : Heap) : Prop where
  check : respects δ seen trace
  recommended : recommendationsFrom seen (trace.map Invocation.event) = true
  absent : persistentAbsence δ seen trace
  move : Change h f
  forward : ∀ step ∈ trace, ordinaryTransition step.before step.after
  earlier : ∀ i u k, h.objects i = some u → u.base.extensible = false → u.base.own k = none →
    ∀ later ∈ trace, missingOK i k later.event

theorem histories {trace : List Invocation}
    (run : Trace r (engine r opts host sort) (fun _ => False) h trace f)
    (safe : ∀ step ∈ trace, Scope P (engine r opts host sort) step)
    (zone : Targets opts P h) (ledger : Tracked P seen h) :
    Inherited.Result (engine r opts host sort) seen h trace f := by
  induction run generalizing seen with
  | nil =>
    refine ⟨⟨rfl,True.intro⟩,rfl,True.intro,.refl _,?_,?_⟩ <;> simp
  | @cons step tail finish executed _ ih =>
    have first := Inherited.checked step (executed.resolve_right id) (safe _ (.head _)) zone ledger
    have rest := ih (fun _ mem => safe _ (.tail _ mem)) (first.change.targets zone) first.known
    have earlier : ∀ i u k, step.before.objects i = some u → u.base.extensible = false →
        u.base.own k = none → ∀ later ∈ step :: tail, missingOK i k later.event := by
      intro i u k live closed miss later mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact first.earlier i u k live closed miss
      obtain ⟨b,p,pr,_⟩ := first.change _ _ live
      obtain ⟨q,_,g⟩ := pr.closed closed
      exact rest.earlier _ _ _ p q (g _ miss) _ mem
    refine ⟨⟨?_,first.bound,rest.check.2⟩,?_,⟨?_,rest.absent⟩,first.change.trans rest.move,?_,earlier⟩
    · rw [List.map_cons,checkFrom,Bool.and_eq_true]
      exact ⟨first.accept,rest.check.1⟩
    · rw [List.map_cons,recommendationsFrom,Bool.and_eq_true]
      exact ⟨first.suggest,rest.recommended⟩
    · intro i k closed miss
      obtain ⟨u,live⟩ := reports_live miss.1
      have kind := (zone.atObject (ledger.closed closed) live).1
      exact earlier _ _ _ live ((ledger.live live).closed closed) ((Callable.absent_iff kind live _).mp miss)
    intro event mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact first.change.forward
    exact rest.forward _ mem

theorem ecma_histories (zone : Targets opts P h) {trace : List Invocation}
    (run : Trace r (engine r opts host sort) (fun _ => False) h trace f)
    (safe : ∀ step ∈ trace, Scope P (engine r opts host sort) step) :
    Inherited.Result (engine r opts host sort) initial h trace f ∧
      ∀ t u, P t → f.objects t = some u →
        MethodTable r opts (engine r opts host sort) f t u (fun _ => False) := by
  have ok := Inherited.histories run safe zone (seen := initial) (fun _ => .inl rfl)
  exact ⟨ok,fun _ _ mem live => Callable.table live ((ok.move.targets zone).atObject mem live).1⟩

end Ecma262.Runtime.InvariantAudit.Inherited
