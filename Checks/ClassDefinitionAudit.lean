import Ecma262.Runtime.ClassAudit

namespace Checks.ClassDefinitionAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ClassAudit
open Ecma262.Runtime.ReferenceRecords
open Ecma262.Runtime.ClassDefinition
open Ecma262.Runtime.LoopAudit (compile pieces slot)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def word : Token := {text := [99,108,97,115,115]}
def left : Token := {text := [123]}
def right : Token := {text := [125]}
def semi : Token := {text := [59]}

/-- An actual ClassExpression parse for class { ; }. The empty element
is retained in the source and excluded from NonConstructorElements. -/
def parsed : Parse {} .ClassExpression [] [word,left,semi,right] := by
  refine Derivation.call (part := [word,left,semi,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word rfl (.skip ?_)) rfl .done
  refine Derivation.call (part := [left,semi,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.skip (.word rfl (.take ?_))) rfl .done
  refine Derivation.call (part := [semi]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := [semi]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := [semi]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp) (.word rfl .done) rfl .done

def passFlags (env : Env) : Env := bindArgs {} env [.pass .Yield,.pass .Await]

def el : IR.ClassElement :=
  ⟨.production .ClassElement [semi] (passFlags (passFlags (passFlags (passFlags (fun _ => false))))) [.terminal [semi]],.empty⟩

def tree (r : Realm) : ClassSyntax := syntaxTree r {} (root parsed) none [el]

theorem compile_empty (r : Realm) :
    compile r {} (root parsed) [] {} false =
      .ok (.expr (classExpression (sourceText (root parsed).span) none [el]
        (.ofConfig {strict := true}) none)) ∧
    Corresponds (tree r) (root parsed) ∧ constructor (tree r) = none ∧ nonConstructors (tree r) = [] :=
  ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem checked_execution (r : Realm) :
    ∃ expr, compile r {} (root parsed) [] {} false = .ok (.expr expr) ∧
    ∀ h final out, Runs (ecmaDispatch r) h (evalValue r (expr.eval r)) final out ↔
      expression (ecmaDispatch r) (tree r) none none h final out := by
  refine ⟨_,(compile_empty r).1,?_⟩
  intro h final out
  exact Iff.of_eq (congrFun (congrFun (congrFun (run_expr_value _ _ _ _ _ _ _) h) final) out)


variable {h final : Heap} {r : Realm} {saved : ExecutionContext} {rest : ContextStack}
    {env : EnvId} {ctor proto : ObjectId} {err : Abrupt}

private theorem restored (active : h.contexts = saved :: rest) (env : EnvId) (v : Value) :
    lexical env (run (ecmaDispatch r) (Program.done (Operand.value v))) h h (.ok (.value v)) := by
  have proof := lex_exit (env := env) (body := run (ecmaDispatch r)
      (Program.done (Operand.value v))) (now := {saved with lexical := some env})
      (stack := rest) active Runs.done rfl rfl
  have same : {WithAudit.installed h saved rest env with contexts := saved :: rest} = h := by
    rw [← active]; rfl
  exact same ▸ proof

theorem explicit_null (active : h.contexts = saved :: rest) (env : EnvId) :
    Runs (ecmaDispatch r) h (evaluateParents r env (some (.done (.value .null)))) h
      (.ok ⟨none,r.functionProto⟩) := by
  change run _ _ _ _ _
  rw [run_parents]
  exact .inl ⟨_,_,restored active env .null,.inl ⟨h,.null,
    .inl ⟨h,(.null,.value .null),⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩⟩

theorem invalid_parent (active : h.contexts = saved :: rest) (env : EnvId) :
    Runs (ecmaDispatch r) h (evaluateParents r env (some (.done (.value .undefined)))) h
      (.error (.fault .typeError)) := by
  change run _ _ _ _ _
  rw [run_parents]
  exact .inl ⟨_,_,restored active env .undefined,.inl ⟨h,.undefined,
    .inl ⟨h,(.undefined,.value .undefined),⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩⟩

/-- Neither the initializer nor the remaining class elements execute
when the computed field key throws. -/
theorem computed_error (r : Realm) (flags : SourceFlags) (init : Node)
    (trailing : List ClassElementSyntax) (err : Abrupt) :
    Runs (ecmaDispatch r) h (pass flags proto ctor
      (⟨el.node,.field (.property ⟨true,.fail err⟩) (some init) []⟩ :: trailing) {})
      h (.error err) := by
  change run _ _ _ _ _
  rw [run_pass]
  exact .inr ⟨_,.inr ⟨_,.inr ⟨_,Runs.done,rfl⟩,rfl⟩,rfl⟩

theorem stop_static (r : Realm) (before after : List StaticElement)
    (b : ClassStaticBlockDefinition) (mid : Heap)
    (first : sequence (addStatic (ecmaDispatch r) r ctor) before h mid (.ok ()))
    (block : dispatchCall (ecmaDispatch r) (.object b.bodyFunction) (.object ctor) []
      mid final (.error err)) :
    Runs (ecmaDispatch r) h (installStatics r ctor (before ++ .block b :: after))
      final (.error err) := by
  change run _ _ _ _ _
  rw [run_installStatics]
  exact sequence_throw _ before after first (.inr ⟨_,block,rfl⟩)

end Checks.ClassDefinitionAudit
