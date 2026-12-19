module

public import Ecma262.Runtime.StatementAudit.Hoistable.Core
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Definitions
public import Ecma262.Runtime.ExpressionCoverage.Core

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable.Returns
open Grammar SourceCode ScriptSyntax
open ExpressionCoverage

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {n x y : Node} {k : NT} {s : Site} {path : List Nat}
    {src : Source} {d : Form}

/-- Body support is tested on the function's own subtree. Parameter
bindings may include a rest identifier but no pattern or initializer. -/
def checkParts (parameters body : Node) :=
  !parameters.contains .BindingPattern && !parameters.contains .Initializer &&
    FunctionBody.simple body && core body

def simpleTree : Node → Bool
  | .production .FunctionDeclaration _ _
      [_,.production .BindingIdentifier ..,_,params,_,_,body,_]
  | .production .GeneratorDeclaration _ _
      [_,_,.production .BindingIdentifier ..,_,params,_,_,body,_]
  | .production .AsyncFunctionDeclaration _ _
      [_,_,.production .BindingIdentifier ..,_,params,_,_,body,_]
  | .production .AsyncGeneratorDeclaration _ _
      [_,_,_,.production .BindingIdentifier ..,_,params,_,_,body,_] =>
    checkParts params body
  | _ => false

theorem inspect_form (d : Form) : simpleTree d.node = checkParts d.parameters d.body := by
  unfold Form.node Form.args Form.kind
  cases d.async <;> cases d.generator <;> rfl

theorem test_form (d : Form) : simpleTree d.node = true ↔
    d.parameters.contains .BindingPattern = false ∧ d.parameters.contains .Initializer = false ∧
      FunctionBody.simple d.body = true ∧ core d.body = true := by
  rw [inspect_form]
  simp only [checkParts,Bool.and_eq_true_iff,Bool.not_eq_true',and_assoc]

theorem includes_plain (plain : Plain x) : simpleTree x = true := by
  obtain ⟨d,rfl,noPattern,noInit,ts,ρ,empty⟩ := plain
  refine (test_form d).mpr ⟨noPattern,noInit,?_⟩
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,xs⟩,_⟩
  all_goals change xs = _ at empty; subst xs; exact ⟨rfl,rfl⟩

/-- Every expression below this body inherits the expression coverage
test. Its actual input derivation and check mode come from the declaration. -/
theorem body (input : Input (ExpressionCoverage.script r opts n) d.kind d.node)
    (shape : FunctionBody.simple d.body = true) (clean : core d.body = true) :
    BodyReady r opts (config r (base r) n) path d :=
  FunctionBody.Declaration.body input shape
    (fun _ loc => core_typed clean loc.position (by decide) (by decide)) path

theorem operands (input : Input (ExpressionCoverage.script r opts n) k x) (test : simpleTree x = true) :
    OperandChildren r opts n path x := by
  intro d eq _ _ _
  subst x
  have tag : d.kind = k := Option.some.inj input.tag
  subst k
  obtain ⟨pattern,init,shape,clean⟩ := (test_form d).mp test
  exact ⟨tree_operands init pattern,body input shape clean⟩

theorem ready_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (test : simpleTree s.tree = true) : OperandsReady r opts n y s k := by
  intro _ _
  refine operands (k := k) ⟨?_,valid_script ok req.occurrence req.inheritance⟩ test
  obtain ⟨_,_,_,eq⟩ := req.production
  have origin := req.original
  rw [eq] at origin ⊢
  exact Bindings.retained origin

theorem local_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k ∈ kinds) (test : simpleTree s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  local_of_operands ok req kind (ready_core ok req test)

end Ecma262.Runtime.StatementAudit.Hoistable.Returns
