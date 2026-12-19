module

public import Ecma262.Runtime.StatementAudit.Hoistable.Parameters
public import Ecma262.Runtime.ExpressionCoverage.Directive.Base
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable.Directive
open Grammar SourceCode ScriptSyntax StrictMode
open ExpressionCoverage

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {n x y : Node} {k : NT} {s : Site} {path : List Nat}
    {src : Source} {d : Form} {ctx : Context}

abbrev Supplied (r : Realm) (opts : Options) (n : Node) :=
  ∀ x, Within n x → ExpressionCoverage.Directive.Supply (ExpressionCoverage.script r opts n) x

/-- Parameter legality, including the restriction on non-simple parameters
in a function containing a Use Strict Directive, comes from acceptance. -/
def simpleTree : Node → Bool
  | .production .FunctionDeclaration _ _
      [_,.production .BindingIdentifier ..,_,_,_,_,body,_]
  | .production .GeneratorDeclaration _ _
      [_,_,.production .BindingIdentifier ..,_,_,_,_,body,_]
  | .production .AsyncFunctionDeclaration _ _
      [_,_,.production .BindingIdentifier ..,_,_,_,_,body,_]
  | .production .AsyncGeneratorDeclaration _ _
      [_,_,_,.production .BindingIdentifier ..,_,_,_,_,body,_] =>
    FunctionLists.body FunctionLists.Nested.accepts body
  | _ => false

theorem inspect_form (d : Form) : simpleTree d.node = FunctionLists.body FunctionLists.Nested.accepts d.body := by
  unfold Form.node Form.args Form.kind
  cases d.async <;> cases d.generator <;> rfl

theorem includes_parameters (d : Form) (old : Parameters.simpleTree d.node = true) :
    simpleTree d.node = true := by
  rw [inspect_form]
  rw [Parameters.inspect_form] at old
  apply FunctionLists.Nested.included
  exact FunctionLists.includes_series (ExpressionCoverage.Directive.old old)

/-- Compile the parameter operands and body at their actual child paths.
A local directive forces strict mode in both subtrees, including when the
outer script is sloppy. The declaration's kind determines its tail flag. -/
theorem inputs (p : Input ctx d.kind d.node) (good : d.Good)
    (s : ExpressionCoverage.Directive.Supply ctx d.node)
    (perm : FunctionLists.Nested.Site ctx d.node)
    (test : FunctionLists.body FunctionLists.Nested.accepts d.body = true) :
    Hoistable.operands ctx.realm ctx.opts (d.inner ctx.cfg) (0::path) d.parameters ∧
    BodyReady ctx.realm ctx.opts ctx.cfg path d := by
  obtain ⟨⟨params,pv⟩,code,bv⟩ := FunctionLists.Nested.parts s p.valid
  exact ⟨ParameterOperands.layout params.toSupply good.1 (.self _) pv (0::path),
    FunctionLists.compile_body (FunctionLists.Nested.supplied code (FunctionLists.Nested.inner_body perm))
      (.self _) ⟨code.grammar (.self _),bv⟩ (FunctionBody.Declaration.body_kind d)
      test (1::path) (d.bodyTail ctx.cfg)⟩

theorem operands (ok : Accepted .script (sourceFeatures r opts) src n)
    (pos : Within n x) (input : Input (ExpressionCoverage.script r opts n) k x)
    (supply : Supplied r opts n) (test : simpleTree x = true) :
    OperandChildren r opts n path x := by
  intro d eq good _ _
  subst x
  have tag : d.kind = k := Option.some.inj input.tag
  subst k
  rw [inspect_form] at test
  exact inputs (d := d) (ctx := ExpressionCoverage.script r opts n) (path := path)
    input good (supply d.node pos)
    ((FunctionLists.Nested.rootScript ok).down pos) test

theorem ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (supply : Supplied r opts n) (test : simpleTree s.tree = true) :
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
    (supply : Supplied r opts n) (test : simpleTree s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  local_of_operands ok req kind (ready ok req supply test)

variable {start : List Nat}

/-- An arbitrary chain of labelled statements may end in an ordinary
function declaration where Annex B permits it. -/
def simpleLabel : Node → Bool
  | .production .LabelledStatement _ _ [_,_,.production .LabelledItem _ _
      [fn@(.production .FunctionDeclaration ..)]] => simpleTree fn
  | .production .LabelledStatement _ _ [_,_,.production .LabelledItem _ _
      [.production .Statement _ _ [inner]]] => simpleLabel inner
  | _ => false

theorem includes_labels (plain : Labelled.Plain x) : simpleLabel x = true := by
  induction plain with
  | function layout fn =>
    have plain := fn
    obtain ⟨d,eq,_⟩ := fn
    have earlier : simpleTree d.node = true :=
      includes_parameters d (Parameters.includes_returns d (by rw [← eq]; exact Returns.includes_plain plain))
    rw [← eq] at earlier
    cases layout
    exact earlier
  | more layout _ ih => cases layout; exact ih

private theorem label_tag (test : simpleLabel x = true) : x.symbol = some .LabelledStatement := by
  rw [simpleLabel.eq_def] at test
  split at test <;> first | contradiction | rfl

private theorem downstream (test : simpleLabel x = true)
    (chain : Labelled.Route x start y path) : simpleLabel y = true := by
  induction chain with
  | first => exact test
  | next _ layout _ ih => cases layout;exact ih

theorem labelled_operands (ok : Accepted .script (sourceFeatures r opts) src n)
    (supply : Supplied r opts n) (test : simpleLabel s.tree = true) : Labelled.Ready r opts n y s k := by
  intro x path chain kind idNode body layout named visit _
  have here := downstream test chain
  cases kind with
  | declaration =>
    obtain ⟨_,_,_,rfl,origin,_⟩ := named
    apply operands (k := .FunctionDeclaration) ok ⟨_,visit.found⟩
      ⟨Bindings.retained origin,valid_script ok visit.found visit.inherited⟩ supply
    cases layout
    exact here
  | statement =>
    rintro ⟨_,_,nt,us,σ,xs,rfl,diff⟩
    cases layout
    change simpleLabel (.production nt us σ xs) = true at here
    exact False.elim (diff (Option.some.inj (label_tag here)))

theorem labelled_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .LabelledStatement)
    (supply : Supplied r opts n) (test : simpleLabel s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  Labelled.local_of_ready ok req kind (labelled_operands ok supply test)

end Ecma262.Runtime.StatementAudit.Hoistable.Directive
