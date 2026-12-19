import Checks.TailForwarding
import Checks.TailMixed
import Ecma262.Runtime.Tail.Resources.Terminals

namespace Checks.TailTerminals
open Ecma262 Runtime Runtime.Tail.Resources Runtime.Tail.Resources.Forwarding
open Runtime.RealmLayout Runtime.RealmStages Checks.RealmLayout
open Checks.TailMixed (outer slot compiled ordinary allocated returns refined strict_translation)
open Checks.TailForwarding (chain through member)
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {h : Heap} {k : Nat} {ctx : ExecutionContext} {env : EnvId} {r : Realm}

private theorem retained (room : Lexical.Room h k) :
    Kept h (allocated h ctx env k) := by
  intro o c live
  have diff : o ≠ ⟨k⟩ := by
    rintro rfl
    rw [(room k (by omega)).2.1] at live
    contradiction
  have later : o ≠ ⟨k+1⟩ := by
    rintro rfl
    rw [(room (k+1) (by omega)).2.1] at live
    contradiction
  simp only [allocated,FunctionDefinitionAudit.installed,FunctionDefinitionAudit.constructed,
    FunctionDefinitionAudit.created,Heap.set,diff,later,ite_false,live]

/-- The expression is the refined FunctionExpression parsed in TailMixedSyntax,
under strict outer code. Nesting through Function.prototype.call is unbounded.
The arrow closure is created *inside* the forwarded call. -/
theorem generated (top : h.contexts.head? = some ctx) (scope : ctx.lexical = some env)
    (room : Lexical.Room h k) (recv : Value) :
    let r := ctx.realm
    let fn := ObjectId.mk k
    let x := Effects.Target.mk fn recv []
    let start := allocated h ctx env k
    let δ := stageDispatch r
    Runs δ h ((ScriptSyntax.functionExpression outer none).eval r) start (.ok (.value (.object fn))) ∧
    Kept h start ∧ Terminals.Terminal δ start x ∧
    ∃ f, f.contexts = h.contexts ∧
      f.envs ⟨k+2⟩ = some (.function (Mixed.initialized fn (slot h ctx env) recv ⟨k+2⟩)) ∧
      Runs δ start x.invoke f (.ok recv) ∧
      ∀ sites, (∀ a ∈ sites, a.live start) → Routed δ start sites x f (.ok recv) := by
  intro r fn x start δ
  obtain ⟨_,built,more⟩ := TailMixed.build top scope room
  have create : Runs δ h (instantiateOrdinaryFunctionExpression outer none)
      start (.ok (.object fn)) :=
    (FunctionDefinitionAudit.anonymous_iff top scope outer none).mpr ⟨_,built,rfl⟩
  obtain ⟨c,live⟩ := built.string
  have link : Terminals.Linked start {} fn r (slot h ctx env)
      ⟨[],Mixed.body r (TailMixed.nested r)⟩ :=
    ⟨⟨c,live.found,live.captured,live.realm,live.callable⟩,compiled _ h ctx env⟩
  have terminal : Terminals.Terminal δ start x :=
    link.ordinary (ordinary _ _ _) (.capture (returns r))
  obtain ⟨finish,act⟩ := Mixed.exists_activation more r fn (slot h ctx env) recv (returns r)
  have go : Runs δ start x.invoke (stacked finish h.contexts) (.ok recv) :=
    Mixed.invoked live.found live.captured live.realm (ordinary h ctx env) (compiled _ h ctx env) act
  exact ⟨create.bind_normal .done,retained room,terminal,stacked finish h.contexts,rfl,act.after.2.1,go,
    fun _ live => (terminal.agrees live).route (terminal.call.mpr go)⟩

/-- A host caller evaluating strict code with access to the initialized global
environment. No undeclared Script Record or fictitious active script is used. -/
def caller (r : Realm) : ExecutionContext :=
  {realm := r,variableEnv := some r.globalEnv,lexical := some r.globalEnv}

def launch (compact : Bool) (a : Site) (n : Nat) (recv : Value) (expr : Syntax.Expr) :
    Program Value := do
  initializeHostDefinedRealm a.realm {legacyBuiltins := {},sharedAccess := .concurrent}
  withContext (caller a.realm) do
    let .value (.object fn) ← expr.eval a.realm | required none
    TailForwarding.invoke compact a n ⟨fn,recv,[]⟩

theorem from_empty (policies : Policies) (n : Nat) (recv : Value) :
    let r := realm policies
    ∃ a b o ctx expr k f,
      let s := Site.mk r o
      let h := stacked b.heap (caller r :: b.heap.contexts)
      let start := allocated h (caller r) r.globalEnv k
      let x := Effects.Target.mk ⟨k⟩ recv []
      Bootstrapped r empty {} .concurrent a b ∧
      ScriptSyntax.translateBody r {strict := true} {} refined.val = .ok (.expr expr) ∧
      Public s start ∧ b.heap.contexts = [ctx] ∧ f.contexts = h.contexts ∧
      Terminals.Terminal (stageDispatch r) start x ∧
      Routed (stageDispatch r) start (chain s n) x f (.ok recv) ∧
      (∀ compact, Runs (stageDispatch r) empty (launch compact s n recv expr)
        (stacked f b.heap.contexts) (.ok recv)) ∧
      f.envs ⟨k+2⟩ = some (.function
        (Mixed.initialized ⟨k⟩ (slot h (caller r) r.globalEnv) recv ⟨k+2⟩)) := by
  intro r
  obtain ⟨a,b,k,o,ctx,boot,stack,link,_,room⟩ := TailForwarding.available policies
  let h := stacked b.heap (caller r :: b.heap.contexts)
  have free : Lexical.Room h k := room
  obtain ⟨create,kept,terminal,f,back,saved,_,route⟩ :=
    generated (ctx := caller r) (env := r.globalEnv) rfl rfl free recv
  have access : Public ⟨r,o⟩ (allocated h (caller r) r.globalEnv k) :=
    link.retained (fun _ _ found => kept found)
  have journey := route _ (member access n)
  refine ⟨a,b,o,ctx,_,k,f,boot,strict_translation r,access,stack,back,terminal,
    journey,?_,saved⟩
  intro compact
  apply boot.run.bind_normal
  apply withContext_restores
  exact create.bind_normal (through access journey compact)

end Checks.TailTerminals
