module

public import Ecma262.Runtime.CallableAudit.RevoArrow

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Revocation
open Invariants InvariantAudit InvariantAudit.Inherited Nested Traps
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
open ProxyAudit (Active current)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f mid origin : Heap} {p t u fn : ObjectId} {c : Cell} {k : Key}
  {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {seen : Ledger} {history : Invariants.History}
local notation "D" => engine r opts host policy
variable {rev : ObjectId} {rc pc : Cell} {owner : Realm} {args : List Value}
    {recv : Value} {q : Attempt α} {ans : Outcome α}
variable {id : EnvId} {it holder : ObjectId} {slots : FunctionSlots}
    {name : JSString} {rhs : Evaluation} {result : Outcome Value} {home : Realm}

theorem cleared_setup (fresh : h.envs id = none)
    (free : h.objects it = none) :
    Move (ProxyAudit.cleared h rev p rc pc)
      (ProxyAudit.cleared (afterSetup h home fn slots args id it) rev p rc pc) := by
  have entry : Move h (afterSetup h home fn slots args id it) := .setup fresh free
  apply Move.grow
  · intro i obj live
    by_cases isP : i = p
    · subst i
      rw [ProxyAudit.cleared,Heap.get_set] at live ⊢
      exact live
    by_cases isR : i = rev
    · subst i
      rw [ProxyAudit.cleared,Heap.get_other _ _ _ _ isP,Heap.get_set] at live ⊢
      exact live
    rw [ProxyAudit.cleared,Heap.get_other _ _ _ _ isP,Heap.get_other _ _ _ _ isR] at live ⊢
    exact setup_fresh free _ _ live
  exact entry.envs

theorem captured_clear (cap : Captured h holder) :
    Captured (ProxyAudit.cleared h rev p rc pc) holder := by
  obtain ⟨env,e,⟨ctx,j,top,lex,path⟩,value⟩ := cap
  refine ⟨env,e,⟨ctx,j,top,lex,?_⟩,value⟩
  clear lex value
  induction path with
  | here found yes => exact .here found yes
  | skip found no next _ ih => exact .skip found no next ih

/-- Right operands have the same expression language as the general
nested-accessor proof. The plan is checked on the cleared heap before
any choice of environment or argument-iterator addresses. -/
def Right (opts : ScriptSyntax.Options) (h : Heap) (holder : ObjectId) (home : Realm)
    (rhs : Evaluation) :=
  ∃ need allowed, Expression home need rhs ∧ Chain opts h need allowed holder ∧
    ∀ i, allowed i → Plan opts h i

theorem Arrow.returns (arrow : Arrow opts h p t u rev fn pc rc home slots holder name rhs)
    (right : Right opts (ProxyAudit.cleared h rev p rc pc) holder home rhs)
    (run : Runs D h (invoke fn (.call recv args)) f result) :
    Effect h f p t u rev ∧ Callable.Published result := by
  obtain ⟨id,it,endHeap,fresh,free,_,body,rfl⟩ := arrow.call_iff.mp run
  let start := afterSetup h home fn slots args id it
  let initial := ProxyAudit.cleared start rev p rc pc
  have before : Move (ProxyAudit.cleared h rev p rc pc) initial :=
    cleared_setup fresh free
  obtain ⟨_,outside,bound⟩ := arrow.captured
  have cap : Captured initial holder :=
    captured_clear (Captured.setup arrow.concise fresh outside bound)
  obtain ⟨need,allowed,expr,chain,deps⟩ := right
  have safe : Safe D initial (evalValue home rhs) :=
    expr.safe (chain.later before) cap (fun _ next i yes => (deps _ yes).sound _ (before.trans next))
  obtain ⟨move,ok⟩ := safe.finish.expose body
  have back : Move endHeap {endHeap with contexts := h.contexts} :=
    .grow (fun _ _ hit => hit) (fun _ _ hit => hit)
  exact ⟨⟨rfl,pc,rc,start,arrow.armed,setup_fresh free,move.toMove.trans back⟩,ok⟩

/-- Calls which necessarily revoke the current proxy, without assuming
a particular return value or a successful continuation. -/
structure Callback (δ : Dispatch) (h : Heap) (p t u rev fn : ObjectId) : Prop where
  active : callable h (some fn)
  invokes : ∀ recv args f out, Runs δ h (invoke fn (.call recv args)) f out →
    Effect h f p t u rev ∧ Callable.Published out

theorem Armed.direct (live : Armed h p t u rev pc rc) : Callback D h p t u rev rev := by
  have active := (callable_some _ _).mpr ⟨_,live.revoke,live.callable⟩
  refine ⟨active,?_⟩
  intro recv args f out run
  have done := (call_invoke active).mpr run
  obtain ⟨rfl,rfl⟩ := (live.run (recv := recv) (args := args) (.refl _) _ _).mp done
  exact ⟨⟨rfl,_,_,_,live,.refl _,.refl _⟩,True.intro⟩

theorem Arrow.callback (arrow : Arrow opts h p t u rev fn pc rc home slots holder name rhs)
    (right : Right opts (ProxyAudit.cleared h rev p rc pc) holder home rhs) :
    Callback D h p t u rev fn := by
  obtain ⟨_,found,on,_⟩ := arrow.function
  exact ⟨(callable_some _ _).mpr ⟨_,found,on⟩,fun _ _ _ _ run => arrow.returns right run⟩

end Ecma262.Runtime.CallableAudit.Revocation
