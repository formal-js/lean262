module

public import Ecma262.Runtime.CallableAuditHistoryExpressions

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Nested
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy

variable {t : Heap} {holder it : ObjectId} {id : EnvId} {slots : FunctionSlots} {args : List Value}
  {outer : FunctionEnv} {name : JSString} {ans : Outcome α} {p : Program α} {a : Property}

/-- Initial-heap facts only. Each node has a finite prototype chain
and a well-founded set of callback dependencies for the operations
its body uses. Subtrees need not capture the same holder or realm.
The argument lists of the eventual calls are unrestricted. -/
inductive Plan (opts : ScriptSyntax.Options) (h : Heap) : ObjectId → Prop where
  | arrow {fn holder : ObjectId} {u : Cell} {slots : FunctionSlots} {home : Realm}
      {x : Evaluation} {outer : FunctionEnv} {need : Request → Prop} {allowed : ObjectId → Prop}
      (found : h.objects fn = some u) (active : u.callable = true)
      (tag : u.flavor = .function slots) (realm : u.realm = some home) (shape : Concise slots)
      (compiled : compileFunction home slots opts = .ok (code (returnStatement home (some x))))
      (outside : h.envs slots.scope = some (.function outer))
      (bound : outer.thisBinding = .initialized (.object holder))
      (expr : Expression home need x)
      (chain : Chain opts h need allowed holder)
      (deps : ∀ i, allowed i → Plan opts h i) :
      Plan opts h fn

theorem Plan.later (pl : Plan opts h fn) (move : Move h f) : Plan opts f fn := by
  induction pl with
  | arrow found active tag realm shape compiled outside bound expr chain _ ih =>
    obtain ⟨_,live,_⟩ := move.bases _ _ found
    exact .arrow live active tag realm shape compiled (move.envs _ _ outside) bound expr
      (chain.later move) ih

/-- Induct on the lookup dependencies, not on a caller-supplied
bound on the number of effects or a claim about their net effect.
Nested calls may change the parent callback's next lookup. -/
theorem Plan.sound (pl : Plan opts h fn) :
    ∀ f, Move h f → Invocable D f fn := by
  induction pl with
  | @arrow fn holder u slots home x outer need allowed found active tag realm shape compiled
      outside bound expr chain _ ih =>
    intro f prior
    obtain ⟨_,live,_⟩ := prior.bases _ _ found
    refine ⟨(callable_some _ _).mpr ⟨_,live,active⟩,?_⟩
    intro recv args last result run
    obtain ⟨id,it,final,fresh,free,_,body,rfl⟩ := (invoked shape live tag realm compiled).mp run
    let entry := afterSetup f home fn slots args id it
    have setup : Move f entry := .setup fresh free
    have start := prior.trans setup
    have cap : Captured entry holder :=
      .setup shape fresh (prior.envs _ _ outside) bound
    have safe : Safe D entry (evalValue home x) :=
      expr.safe (chain.later start) cap (fun _ next i yes => ih i yes _ (start.trans next))
    obtain ⟨effects,ok⟩ := safe.finish.expose body
    have back : Move final {final with contexts := f.contexts} :=
      .grow (fun _ _ hit => hit) (fun _ _ hit => hit)
    exact ⟨⟨(setup.trans effects.toMove).trans back,rfl⟩,ok⟩

theorem Plan.callback (pl : Plan opts h fn) : Callback r D h fn recv args :=
  (pl.sound _ (.refl _)).callback

theorem Plan.call (pl : Plan opts h fn) {out : Outcome Value}
    (run : Runs D h (invoke fn (.call recv args)) f out) :
    Restored h f ∧ Callable.Published out ∧ Plan opts f fn := by
  obtain ⟨move,ok⟩ := (pl.sound (r := r) (host := host) (policy := policy) _ (.refl _)).2 _ _ _ _ run
  exact ⟨move,ok,pl.later move.toMove⟩

end Ecma262.Runtime.CallableAudit.Nested
