import Checks.TailMixedSyntax
import Ecma262.Runtime.Tail.Resources.MixedDirect
import Ecma262.Runtime.FunctionDefinitionAudit.Expression

namespace Checks.TailMixed
open Ecma262 Grammar Runtime Runtime.Tail.Resources
open Lexical (Room atStack Fresh)
open FunctionDefinitionAudit (Built installed closure constructed)
open InvariantAudit.Callable (context)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {h : Heap} {k : Nat} {ctx : ExecutionContext} {env : EnvId}

def allocated (h : Heap) (ctx : ExecutionContext) (env : EnvId) (k : Nat) :=
  let m := installed h ctx outer env ctx.privateEnv ⟨k⟩ JSString.empty
  constructed m ctx.realm ⟨k⟩ (closure h ctx outer env ctx.privateEnv JSString.empty) ⟨k+1⟩

theorem build (top : h.contexts.head? = some ctx) (scope : ctx.lexical = some env)
    (room : Room h k) :
    let f := allocated h ctx env k
    Runs (ecmaDispatch ctx.realm) h ((ScriptSyntax.functionExpression outer none).eval ctx.realm)
      f (.ok (.value (.object ⟨k⟩))) ∧
    Built h ctx outer (.inl (.str JSString.empty)) env ctx.privateEnv ⟨k⟩ f ∧
    Room f (k+2) := by
  intro f
  have built : Built h ctx outer (.inl (.str JSString.empty)) env ctx.privateEnv ⟨k⟩ f := by
    refine ⟨(room _ (Nat.le_refl _)).2.1,JSString.empty,rfl,?_⟩
    change ∃ p, (installed h ctx outer env ctx.privateEnv ⟨k⟩ JSString.empty).objects p = none ∧
      (⟨k⟩ : ObjectId) ≠ p ∧ _
    refine ⟨⟨k+1⟩,?_,by simp,rfl⟩
    have ne : k+1 ≠ k := by omega
    simp only [installed,FunctionDefinitionAudit.created,Heap.set,ObjectId.mk.injEq,
      ne,ite_false]
    exact (room _ (Nat.le_succ _)).2.1
  refine ⟨?_,built,?_⟩
  · have create : Runs (ecmaDispatch ctx.realm) h
        (instantiateOrdinaryFunctionExpression outer none) f (.ok (.object ⟨k⟩)) :=
      (FunctionDefinitionAudit.anonymous_iff top scope outer none).mpr ⟨_,built,rfl⟩
    exact create.bind_normal .done
  · intro i high
    obtain ⟨e,obj,gen⟩ := room i (by omega)
    have diff : i ≠ k := by omega
    have later : i ≠ k+1 := by omega
    simp only [Fresh,f,allocated,installed,constructed,FunctionDefinitionAudit.created,
      Heap.set,ObjectId.mk.injEq,diff,later,ite_false,e,obj,gen,and_self]

/-- The same execution witnesses strict binding and lexical lookup: the function
and its constructor prototype are allocated by evaluating the parsed expression.
Both invocations run the actual compiler and [[Call]] dispatch. The smaller
evaluation agrees on the final heap before returning to the initial stack. -/
theorem strict_captures (top : h.contexts.head? = some ctx) (scope : ctx.lexical = some env)
    (room : Room h k) (recv : Value) :
    ∃ expr : Syntax.Expr, ScriptSyntax.translateBody ctx.realm {strict := true} {} refined.val =
      .ok (.expr expr) ∧ ∃ start finish : Heap,
      let r := ctx.realm
      let D := ecmaDispatch r
      let fn := ObjectId.mk k
      let s := slot h ctx env
      let id := EnvId.mk (k+2)
      let site := Mixed.ready start r fn s id recv ⟨k+2⟩ ⟨k+3⟩
      Runs D h (expr.eval r) start (.ok (.value (.object fn))) ∧
      Runs D start (invoke fn (.call recv [])) (atStack finish h.contexts) (.ok recv) ∧
      Runs D start (Mixed.direct r fn s (nested r) recv) (atStack finish h.contexts) (.ok recv) ∧
      Runs D site (evalValue r (Mixed.expression r (nested r))) finish (.ok recv) ∧
      Runs D site (Mixed.lowered (nested r)) finish (.ok recv) ∧
      finish.contexts = ({realm := r,function := some fn,origin := s.origin} : ExecutionContext)
        :: h.contexts ∧
      finish.envs id = some (.function (Mixed.initialized fn s recv ⟨k+2⟩)) ∧
      ∃ arrow child it,
        let here := context r fn s id
        let d := Mixed.destination site here id (nested r) arrow
        let a := (returns r).closureAt site here id
        let u := a.ready (atStack d []) arrow child it
        Runs D (atStack d []) (Lexical.target arrow) (atStack u []) (.ok recv) ∧
        u.contexts.length = 1 ∧ Agreement (a.ready d arrow child it).contexts u.contexts ∧
        u.envs id = site.envs id ∧ TemplateAudit.Exact D u resolveThisBinding u recv ∧
        atStack finish [] = atStack u [] := by
  obtain ⟨run,built,more⟩ := build top scope room
  obtain ⟨c,live⟩ := built.string
  obtain ⟨finish,act⟩ := Mixed.exists_activation more ctx.realm ⟨k⟩ (slot h ctx env)
    recv (returns ctx.realm)
  have invoked := Mixed.invoked (initial := ctx.realm) (host := {}) (policy := none)
    live.found live.captured live.realm (ordinary h ctx env) (compiled _ h ctx env) act
  have site := Mixed.prepared (allocated h ctx env k) ctx.realm ⟨k⟩ (slot h ctx env) ⟨k+2⟩ recv
    ⟨k+2⟩ ⟨k+3⟩
  have expr := (site.values (initial := ctx.realm) (host := {}) (policy := none) (r := ctx.realm)
    (returns ctx.realm)).mpr ⟨act.move,rfl⟩
  have direct := (Mixed.specialize live.found live.captured live.realm (ordinary h ctx env)
    (compiled _ h ctx env) (returns ctx.realm)).mp invoked
  refine ⟨_,strict_translation _,_,finish,run,invoked,direct,expr,
    (site.equivalent (returns ctx.realm)).mp expr,act.after.1,act.after.2.1,?_⟩
  exact site.last act.move

/-- An explicit nonempty caller stack, with an arbitrary suspended stack. This
minimal test fixture supplies a declarative environment and fresh storage.
The more general strict_captures also accepts existing objects and realms. -/
def seed (r : Realm) (rest : ContextStack) : Heap :=
  {objects := fun _ => none,envs := fun i => if i = ⟨0⟩ then
     some (.declarative (.create none)) else none,
   contexts := {realm := r,lexical := some ⟨0⟩} :: rest}

theorem realizes (r : Realm) (rest : ContextStack) (recv : Value) :
    let h := seed r rest
    ∃ expr : Syntax.Expr, ScriptSyntax.translateBody r {strict := true} {} refined.val =
      .ok (.expr expr) ∧ ∃ start fn finish,
      Runs (ecmaDispatch r) h (expr.eval r) start (.ok (.value (.object fn))) ∧
      Runs (ecmaDispatch r) start (invoke fn (.call recv [])) finish (.ok recv) ∧
      finish.contexts = h.contexts := by
  intro h
  have room : Room h 1 := by
    intro j high
    have ne : j ≠ 0 := by omega
    simp only [Fresh,h,seed,EnvId.mk.injEq,ne,ite_false,and_self]
  obtain ⟨expr,translated,_,_,create,invoked,_⟩ :=
    strict_captures (ctx := {realm := r,lexical := some ⟨0⟩}) (env := ⟨0⟩)
      rfl rfl room recv
  exact ⟨expr,translated,_,_,_,create,invoked,rfl⟩

end Checks.TailMixed
