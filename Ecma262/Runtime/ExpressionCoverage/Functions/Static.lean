module

public import Ecma262.Runtime.ExpressionCoverage.Functions.Binding
public import Ecma262.Runtime.ExpressionCoverage.Arrow.Static
public import Ecma262.Runtime.ExpressionCoverage.Functions.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Functions
open Grammar ASI SourceAgreement.Localization Layouts ParameterAudit
open StatementAudit.Bindings (Retained)
open SourceCode ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {k : NT} {x y n : Node} {xs ys : List Node} {ts : Grammar.Stream}
  {ρ : Env} {c cfg : Config} {r : Realm} {opts : Options} {src : Source} {path : List Nat}

open AnnexC StrictMode
variable {d : Form} {id : Frame} {strict : Bool} {features : Features}

def Form.inner (d : Form) (cfg : Config) := {cfg with strict := hasUseStrictDirective d.body || cfg.strict}

/-- Strict code stays strict in a function. -/
theorem Form.inner_of_strict (d : Form) {cfg : Config} (h : cfg.strict = true) : d.inner cfg = cfg := by
  cases cfg
  simp only at h
  subst h
  simp [Form.inner]
def Form.index (d : Form) := (if d.async then 1 else 0) + (if d.generator then 1 else 0) + 1
def Form.bodyPath (d : Form) := (d.index + d.name.toList.length + 4) ::
  (if d.async || d.generator then [0] else [])

private theorem named (d : Form) (id : Frame) (bind : d.binding = some id) (outer : Bool) :
    occurrence d.node [d.index] = some (id.node .BindingIdentifier) ∧
    atPath outer d.node [d.index] = some (outer || hasUseStrictDirective d.body) := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,b,_,_,_,_,_,_,_,_⟩
  all_goals change b = _ at bind; subst b; refine ⟨rfl,?_⟩; cases outer <;> try rfl
  all_goals
    simp [Form.node,Form.kind,goal,Form.args,Form.name,Form.body,Form.bodyFrame,
      Form.parameters,Form.index,Form.block,Frame.node,GeneratorDefinitionAudit.Kind.goal,
      GeneratorDefinitionAudit.Kind.body,atPath,mode,Node.children,childStrict,
      entersStrictFunction,Node.symbol,functionCode,Contains.ordinaryOrGenerator,isBody]
  all_goals apply Bool.eq_iff_iff.mpr; simp

theorem name_checks (v : Valid ctx d.node) (bind : d.binding = some id) :
    validIdentifier (d.inner ctx.cfg).strict ctx.cfg.moduleGoal (id.node .BindingIdentifier) = true ∧
      ∃ name, identifierStringValue (id.node .BindingIdentifier) = some name := by
  obtain ⟨occ,q⟩ := named d id bind ctx.cfg.strict
  have h := bindingChecks (v.every _ _ _ occ q).2
  rw [Bool.or_comm] at h
  exact h

theorem body_pos (d : Form) (outer pending : Bool) :
    occurrence d.node d.bodyPath = some d.block ∧
    atPath outer d.node d.bodyPath pending = some (outer || hasUseStrictDirective d.body) := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩
  all_goals refine ⟨rfl,?_⟩; cases outer <;> try rfl
  all_goals
    simp [Form.node,Form.kind,goal,Form.args,Form.name,Form.body,Form.bodyFrame,
      Form.parameters,Form.index,Form.bodyPath,Form.block,Frame.node,GeneratorDefinitionAudit.Kind.goal,
      GeneratorDefinitionAudit.Kind.body,atPath,mode,Node.children,childStrict,
      pendingArrow,entersStrictFunction,Node.symbol,functionCode,Contains.ordinaryOrGenerator,isBody]
  all_goals apply Bool.eq_iff_iff.mpr; simp

private theorem body_query {outer pending : Bool}
    (found : occurrence n path = some d.node) (query : atPath outer n path pending = some strict) :
    atPath outer n (path ++ d.bodyPath) pending = some (strict || hasUseStrictDirective d.body) := by
  induction path generalizing n outer pending with
  | nil =>
    cases found
    change some (mode outer d.node) = some strict at query
    have eq : mode outer d.node = outer := by
      unfold mode Form.node Form.kind goal
      cases d.async <;> cases d.generator <;> cases outer <;> rfl
    rw [eq] at query
    cases query
    exact (body_pos d _ _).2
  | cons i rest ih =>
    cases pos : n.children[i]? <;> simp only [occurrence,pos,Bind.bind,Option.bind] at found
    · contradiction
    simp only [atPath,pos,Bind.bind,Option.bind,List.cons_append] at query ⊢
    exact ih found query

theorem body_scope (d : Form) : checkScope d.body = checkScope d.block := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> rfl

theorem body_labels (d : Form) (cfg : Config) :
    validLabelsFor cfg d.body = validLabelsFor cfg d.block := by
  have eq (q : Labels.Check) : Labels.inspect q d.body {} = Labels.inspect q d.block {} := by
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> first | rfl | exact Bool.or_false _
  simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,eq]

structure Static (ctx : Context) (d : Form) : Prop where
  checked : checkFunction ctx.cfg d.node = .ok ()
  scope : checkScope d.body = .ok ()
  labels : validLabelsFor (d.inner ctx.cfg) d.body = true

/-- These three checks come from the Script's source traversals even
for deeply nested expressions inheriting strict mode. Name validation
and String availability follow separately from the local Input. -/
theorem static_script (ok : Accepted .script features src n)
    (found : occurrence n path = some d.node)
    (query : atPath (scriptIsStrict n) n path = some strict)
    (aligned : ctx.cfg = {Entry.config .script features with strict}) :
    Static ctx d := by
  have checked := Arrow.outside ok found query
  have atBlock := occurrence_append found (body_pos d false false).1
  obtain ⟨labels,scope⟩ := Arrow.statements (f := d.code) ok atBlock (body_query found query)
  refine ⟨?_,(body_scope d).trans scope,?_⟩
  · rw [aligned]
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> exact checked
  · rw [aligned,body_labels,Form.inner,Bool.or_comm]
    exact labels

end Ecma262.Runtime.ExpressionCoverage.Functions
