module

public import Ecma262.Runtime.StatementAudit.Hoistable.Returns
public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Layout
public import Ecma262.Runtime.ExpressionCoverage.Script

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable.Parameters
open Grammar SourceCode ScriptSyntax StrictMode
open ExpressionCoverage
open ExpressionCoverage.Script (Supply)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {n x y : Node} {k : NT} {s : Site} {path : List Nat}
    {src : Source} {d : Form} {ctx : Context}

/-- Only the declaration kind and function body are screened here. The
parameter list is covered by its actual generated layout, including
destructuring, defaults, rest bindings and a possible trailing comma. -/
def simpleTree : Node → Bool
  | .production .FunctionDeclaration _ _
      [_,.production .BindingIdentifier ..,_,_,_,_,body,_]
  | .production .GeneratorDeclaration _ _
      [_,_,.production .BindingIdentifier ..,_,_,_,_,body,_]
  | .production .AsyncFunctionDeclaration _ _
      [_,_,.production .BindingIdentifier ..,_,_,_,_,body,_]
  | .production .AsyncGeneratorDeclaration _ _
      [_,_,_,.production .BindingIdentifier ..,_,_,_,_,body,_] =>
    FunctionBody.simple body
  | _ => false

theorem inspect_form (d : Form) : simpleTree d.node = FunctionBody.simple d.body := by
  unfold Form.node Form.args Form.kind
  cases d.async <;> cases d.generator <;> rfl

theorem includes_returns (d : Form) (old : Returns.simpleTree d.node = true) :
    simpleTree d.node = true := by
  rw [inspect_form]
  exact ((Returns.test_form d).mp old).2.2.1

/-- A body that is empty or consists solely of a return statement cannot
start a strict-mode directive prologue. Parameter expressions therefore
inherit the same mode as the surrounding declaration. -/
theorem parameters_valid (input : Input ctx d.kind d.node) (test : FunctionBody.simple d.body = true) :
    Valid ctx d.parameters := by
  apply input.valid.child (Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.parameters_mem d)
  intro rest
  have eq : mode ctx.cfg.strict d.node = ctx.cfg.strict ∧
      pendingArrow d.node d.parameters = false := by
    unfold Form.node Form.kind goal
    cases d.async <;> cases d.generator <;> cases ctx.cfg.strict <;> exact ⟨rfl,rfl⟩
  have off : entersStrictFunction d.node d.parameters = false := by
    change (functionCode d.kind .FormalParameters &&
      d.args.any (fun n => n.symbol.any isBody && hasUseStrictDirective n)) = false
    have no := FunctionBody.noDirective test
    have none : d.args.any (fun n => n.symbol.any isBody && hasUseStrictDirective n) = false := by
      simp [Form.args,Form.name,Form.parameters,ParameterAudit.Frame.node,no,Node.symbol,Option.any,isBody]
    rw [none,Bool.and_false]
  simp [eq.1,eq.2,childStrict,off]

theorem inputs (ok : Accepted .script (sourceFeatures r opts) src n)
    (pos : Within n d.node) (input : Input (ExpressionCoverage.script r opts n) d.kind d.node)
    (good : d.Good) (supply : Supply r opts n) (test : FunctionBody.simple d.body = true) :
    Hoistable.operands r opts (d.inner (config r (base r) n)) (0::path) d.parameters ∧
    BodyReady r opts (config r (base r) n) path d := by
  have smaller : Smaller (ExpressionCoverage.script r opts n) d.node :=
    fun _ below => supply _ (pos.trans below.position)
  constructor
  · have same : d.inner (config r (base r) n) = config r (base r) n := by
      simp [Form.inner,FunctionBody.noDirective test]
    rw [same]
    have all := ParameterOperands.supply ok.parsed pos smaller (Bool.or_false _)
    exact ParameterOperands.layout all good.1 (child (Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.parameters_mem d)).position
      (parameters_valid input test) (0::path)
  · exact FunctionBody.Declaration.body input test (FunctionBody.Expressions.of_smaller smaller
      (child (FunctionBody.Declaration.member d)).position) path

theorem operands (ok : Accepted .script (sourceFeatures r opts) src n)
    (pos : Within n x) (input : Input (ExpressionCoverage.script r opts n) k x)
    (supply : Supply r opts n) (test : simpleTree x = true) :
    OperandChildren r opts n path x := by
  intro d eq good _ _
  subst x
  have tag : d.kind = k := Option.some.inj input.tag
  subst k
  rw [inspect_form] at test
  exact inputs ok pos input good supply test

theorem ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (supply : Supply r opts n) (test : simpleTree s.tree = true) :
    OperandsReady r opts n y s k := by
  intro _ _
  refine operands (k := k) ok ⟨_,req.occurrence⟩
    ⟨?_,valid_script ok req.occurrence req.inheritance⟩ supply test
  obtain ⟨_,_,_,eq⟩ := req.production
  have origin := req.original
  rw [eq] at origin ⊢
  exact Bindings.retained origin

theorem local_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k ∈ kinds)
    (supply : Supply r opts n) (test : simpleTree s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  local_of_operands ok req kind (ready ok req supply test)

end Ecma262.Runtime.StatementAudit.Hoistable.Parameters
