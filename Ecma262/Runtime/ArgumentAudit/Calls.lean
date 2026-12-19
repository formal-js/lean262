module

public import Ecma262.Runtime.ArgumentAudit.Evaluation
public import Ecma262.Runtime.ReferenceRecords.Super
public import Ecma262.Runtime.LiteralBounds
public import Ecma262.Runtime.Syntax

@[expose] public section

namespace Ecma262.Runtime.ArgumentAudit
open Grammar ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap}

/-- Retain the Reference while evaluating the call's arguments.
Check callability and prepare any tail transfer only after those
arguments have completed normally. -/
def invokeWith (δ : Dispatch) (fn : Value) (source : Operand)
    (args : Effect (List Value)) (tail : Bool) : Effect Value :=
  followed (receiver source) fun recv =>
  followed args fun actual =>
  followed (slot Cell.callable fn) fun ok =>
    if ok then followed (if tail then releaseFrame else success ()) fun _ =>
      dispatchCall δ fn recv actual
    else ReferenceRecords.failure .typeError

theorem run_invocation (fn : Value) (source : Operand) (items : List ArgumentItem) (tail : Bool) :
    run δ (evaluateCall fn source (argumentListEvaluation r items) tail) =
      invokeWith δ fn source (arguments δ r items []) tail := by
  rw [run_evaluateCall,run_arguments]
  rfl

theorem run_constructor (expr : Evaluation) (items : List ArgumentItem) :
    run δ (evaluateNew r expr (argumentListEvaluation r items)) =
      followed (evaluateValue δ r expr) fun ctor =>
      followed (arguments δ r items []) fun actual =>
      followed (slot Cell.constructor ctor) fun ok =>
        if ok then followed (invokeConstructor δ ctor actual none) fun o => success (.object o)
        else ReferenceRecords.failure .typeError := by
  rw [run_evaluateNew,run_arguments]

theorem run_super (items : List ArgumentItem) :
    run δ (superCall r (argumentListEvaluation r items)) =
      followed newTarget fun
      | .object nt =>
        followed (withFunction fun _ f => prototype δ f.functionObject) fun ctor =>
        followed (arguments δ r items []) fun actual =>
        followed (slot Cell.constructor ctor) fun ok =>
          if ok then followed (invokeConstructor δ ctor actual (some nt)) (initializeThis δ r)
          else ReferenceRecords.failure .typeError
      | _ => unavailable := by
  rw [run_superCall]
  congr 1
  funext target
  cases target <;> simp only [fromTarget,run_arguments]

def substitutions (δ : Dispatch) (r : Realm) (site : TemplateSite) (literal : Node)
    (subs : List Evaluation) : Effect (List Value) :=
  followed (run δ (LiteralBounds.getTemplateObject r site literal)) fun template =>
    followed (arguments δ r (subs.map ArgumentItem.single) []) fun values =>
      success (.object template :: values)

/-- The template site the compiler actually emits, where GetTemplateObject
can reuse the registry entry before evaluating any substitutions. -/
theorem run_site (site : TemplateSite) (literal : Node) (subs : List Evaluation) :
    run δ (LiteralBounds.arguments r site literal subs) = substitutions δ r site literal subs := by
  simp only [LiteralBounds.arguments,substitutions,Bind.bind,pure,run_bind,run_substitutions,run_done]

theorem run_tagged (tag : Evaluation) (site : TemplateSite) (literal : Node)
    (subs : List Evaluation) (tail : Bool) :
    run δ (LiteralBounds.taggedTemplate r tag site literal subs tail) =
      followed (run δ tag) fun source =>
      followed (ReferenceRecords.get δ r source) fun pair =>
      followed (invokeWith δ pair.1 pair.2 (substitutions δ r site literal subs) tail)
        fun value => success (.value value) := by
  simp only [LiteralBounds.taggedTemplate,Bind.bind,pure,run_bind,run_get,run_evaluateCall,run_site,
    run_done,invokeWith]

def direct (r : Realm) (fn : Value) : Operand → Bool
  | .ref ⟨.binding _ name,_⟩ => name == lit "eval" && fn == .object r.evalFunction
  | _ => false

def applyArgs (δ : Dispatch) (r : Realm) (strict tail : Bool)
    (items : List ArgumentItem) (fn : Value) (source : Operand) : Effect Operand :=
  if direct r fn source then
    followed (arguments δ r items []) fun
      | [] => success (.value .undefined)
      | first :: _ =>
        followed (run δ (Program.issue (.directEval r first strict))) fun value =>
          success (.value value)
  else
    followed (invokeWith δ fn source (arguments δ r items []) tail) fun value =>
      success (.value value)

def compiledExpr (δ : Dispatch) (r : Realm) : Syntax.Translation Syntax.Part → Effect Operand
  | .ok (.expression x) => run δ (x.eval r)
  | _ => unavailable

/-- Direct eval consumes only the first value but evaluates every
argument. In particular, a later failing spread prevents the eval. -/
theorem run_callExpr (cfg : Config) (legacy tail : Bool) (callee : Syntax.Expr)
    (items : List IR.Arg) :
    compiledExpr δ r (Syntax.callExpr r cfg legacy tail callee items) =
      followed (run δ (callee.eval r)) fun value =>
      followed (ReferenceRecords.get δ r value) fun pair =>
        applyArgs δ r cfg.strict tail (IR.Arg.denoteAll r items) pair.1 pair.2 := by
  simp only [Syntax.callExpr,compiledExpr,IR.Expr.eval,IR.Code.denote,Bind.bind,pure,Except.pure,
    run_bind,run_get]
  congr 1
  funext value
  congr 1
  funext pair
  rcases pair with ⟨fn,ref⟩
  rcases ref with _|⟨(_|⟨i,n⟩|_),s⟩
  all_goals try solve | simp only [applyArgs,direct,Bool.false_eq_true,ite_false,run_bind,run_invocation,run_done]
  dsimp only
  split
  · rename_i ok
    have yes : direct r fn (.ref ⟨.binding i n,s⟩) = true := ok
    rw [applyArgs,ite_eq_left yes,run_bind,run_arguments]
    congr 1
    funext args
    cases args <;> simp only [run_bind,run_done]
  · rename_i nope
    have no : direct r fn (.ref ⟨.binding i n,s⟩) ≠ true := nope
    rw [applyArgs,ite_eq_right no]
    simp only [run_bind,run_invocation,run_done]

end Ecma262.Runtime.ArgumentAudit
