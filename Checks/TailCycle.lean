import Checks.TailLexical
import Ecma262.Runtime.Tail.Resources.LexicalCycle

namespace Checks.TailCycle
open Ecma262 Runtime Runtime.Tail.Resources.Lexical Checks.TailLexical
open EnvironmentRecords (store)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Evaluate () => this() before initializing its enclosing function's
this binding. The harness then binds that same closure as the receiver,
creating a genuine cycle without predicting the result of allocation. -/
def recursive (r : Realm) (factory : ObjectId) : Program ObjectId := do
  let id ← newEnv (.function (.create factory false r.globalEnv none))
  let .value (.object fn) ← withContext (site r factory id)
      ((ScriptSyntax.arrowExpression (program true)).eval r) | required none
  bindThisValue id (.object fn)
  return fn

variable {h : Heap} {k : Nat}

theorem build (r : Realm) (factory : ObjectId) (room : Room h k) :
    ∃ f, ∃ table : Table {},
      Runs (ecmaDispatch r) h (recursive r factory) f (.ok ⟨k⟩) ∧
      Closed table f (fun fn => fn = ⟨k⟩) ∧ Room f (k+1) := by
  let env := FunctionEnv.create factory false r.globalEnv none
  let bare := store h ⟨k⟩ (.function env)
  let ctx := site r factory ⟨k⟩
  let here := atStack bare (ctx :: bare.contexts)
  let a := certified here ctx ⟨k⟩ true
  let made := ArrowAudit.installed here ctx ⟨k⟩ (program true) ⟨k⟩ JSString.empty
  let done := atStack made bare.contexts
  let outer := {env with thisBinding := .initialized (.object ⟨k⟩)}
  let f := store done ⟨k⟩ (.function outer)
  have alloc : Runs (ecmaDispatch r) h (newEnv (.function env)) bare (.ok ⟨k⟩) :=
    .step (.newEnv (room k (Nat.le_refl _)).1) .done
  have body : Runs (ecmaDispatch r) here ((ScriptSyntax.arrowExpression (program true)).eval r)
      made (.ok (.value (.object ⟨k⟩))) :=
    (ArrowAudit.evaluation _).mpr ⟨⟨k⟩,⟨ctx,⟨k⟩,JSString.empty,rfl,rfl,
      (room k (Nat.le_refl _)).2.1,rfl,rfl⟩,rfl⟩
  have capture : Runs (ecmaDispatch r) bare
      (withContext ctx ((ScriptSyntax.arrowExpression (program true)).eval r))
      done (.ok (.value (.object ⟨k⟩))) :=
    GlobalAudit.restored.mpr ⟨made,body,rfl⟩
  have bind : Runs (ecmaDispatch r) done (bindThisValue ⟨k⟩ (.object ⟨k⟩)) f (.ok ()) :=
    (EnvironmentRecords.bind_this_iff (h := done) (i := ⟨k⟩) (f := env) EnvironmentRecords.at_store).mpr
      (.inl ⟨rfl,rfl,rfl⟩)
  refine ⟨f,extend (fun _ => none) k a,?_,?_,?_⟩
  · exact alloc.bind_normal (capture.bind_normal (bind.bind_normal .done))
  · rintro _ rfl
    exact ⟨a,⟨k⟩,⟨by simp [extend],⟨_,Heap.get_set ..,rfl,rfl,rfl⟩,outer,
      EnvironmentRecords.at_store,rfl⟩,rfl,rfl⟩
  · intro i high
    have diff : i ≠ k := by omega
    obtain ⟨envFree,objFree,genFree⟩ := room i (by omega)
    simp only [Fresh,f,store,done,atStack,made,ArrowAudit.installed,
      FunctionDefinitionAudit.created,Heap.set,here,bare,EnvId.mk.injEq,ObjectId.mk.injEq,
      diff,ite_false,envFree,objFree,genFree,and_self]

/-- No finite return, throw or out-of-fuel completion can be inferred.
Every finite prefix nevertheless exists, with bounded released frames. -/
theorem self_recursion (r : Realm) (factory : ObjectId) (room : Room h k) :
    ∃ f, ∃ table : Table {},
      Runs (ecmaDispatch r) h (recursive r factory) f (.ok ⟨k⟩) ∧
      (∀ z out, ¬Runs (ecmaDispatch r) f (target ⟨k⟩) z out) ∧
      (∀ z out, ¬Runs (ecmaDispatch r) f (execute table ⟨k⟩) z out) ∧
      ∀ n, ∃ z, Prefix (ecmaDispatch r) table f ⟨k⟩ n z ⟨k⟩ ∧ Room z (k+1+n) := by
  obtain ⟨f,table,made,loop,fresh⟩ := build r factory room
  refine ⟨_,_,made,fun _ _ => loop.no_return rfl,fun _ _ => loop.no_repeat rfl,?_⟩
  intro n
  obtain ⟨z,last,run,_,rfl,room'⟩ := loop.prefix (ecmaDispatch r) rfl fresh n
  exact ⟨z,run,room'⟩

end Checks.TailCycle
