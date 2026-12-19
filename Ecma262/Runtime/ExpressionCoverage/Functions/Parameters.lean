module

public import Ecma262.Runtime.ExpressionCoverage.Functions.Compiler
public import Ecma262.Runtime.StatementAudit.Hoistable.Operands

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
open LegacyAudit (Pass)
variable {d : Form} {strict : Bool} {addr : List Nat}

def Form.slot (d : Form) := d.index + d.name.toList.length + 1

theorem param_occurrence (d : Form) :
    occurrence d.node [d.slot] = some d.parameters := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> rfl

private theorem param_query (d : Form) (outer pending : Bool) (rest : List Nat) :
    atPath outer d.node (d.slot :: rest) pending =
      atPath (outer || hasUseStrictDirective d.body) d.parameters rest := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> cases outer <;> try rfl
  all_goals
    simp only [Form.node,Form.args,Form.parameters,Form.slot,Form.name,Form.index,
      ite_true,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,Option.map_some,
      Option.map_none,Option.toList,List.length_cons,List.length_nil,
      atPath,Node.children,List.getElem?_cons_succ,List.getElem?_cons_zero,Bind.bind,Option.bind]
    congr 1
    all_goals apply Bool.eq_iff_iff.mpr; simp [mode,Form.kind,goal,Form.body,Form.bodyFrame,Form.block,
      Frame.node,GeneratorDefinitionAudit.Kind.goal,GeneratorDefinitionAudit.Kind.body,
      Node.symbol,childStrict,entersStrictFunction,Node.children,functionCode,
      Contains.ordinaryOrGenerator,isBody]

private theorem param_path {outer pending : Bool}
    (found : occurrence n addr = some d.node)
    (query : atPath outer n addr pending = some strict) (rest : List Nat) :
    atPath outer n (addr ++ d.slot :: rest) pending =
      atPath (strict || hasUseStrictDirective d.body) d.parameters rest := by
  induction addr generalizing outer pending n with
  | nil =>
    cases found
    change some (mode outer d.node) = some strict at query
    have eq : mode outer d.node = outer := by
      unfold mode Form.node Form.kind goal
      cases d.async <;> cases d.generator <;> cases outer <;> rfl
    rw [eq] at query
    cases query
    exact param_query d _ _ _
  | cons i more ih =>
    cases pos : n.children[i]? <;> simp only [occurrence,pos,Bind.bind,Option.bind] at found
    · contradiction
    simp only [atPath,pos,Bind.bind,Option.bind,List.cons_append] at query ⊢
    exact ih found query

theorem parameter_names (checked : Static ctx d) : Pass (boundNames d.parameters) := by
  cases g : d.generator with
  | true =>
    obtain ⟨names,_,bound,_⟩ := (accepts g checked).2.2.1
    exact ⟨names,bound⟩
  | false =>
    have fn := checked.checked
    have rule : checkFunction ctx.cfg d.ordinary.node = .ok () := by
      rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> first | contradiction | exact fn
    exact Ecma262.Runtime.StatementAudit.Hoistable.ordinary_names rule

/-- The formal parameter translations needed here reduce to patterns
and default initializers. In particular identifier-only lists require
no expression induction. -/
theorem parameter_inputs (ok : Accepted .script (sourceFeatures ctx.realm ctx.opts) src n)
    (found : occurrence n addr = some d.node)
    (query : atPath (scriptIsStrict n) n addr = some ctx.cfg.strict)
    (mod : ctx.cfg.moduleGoal = false) (good : d.Good) (checked : Static ctx d)
    (more : StatementAudit.Hoistable.operands ctx.realm ctx.opts (d.inner ctx.cfg) (0::path) d.parameters) :
    inputs ctx.realm ctx.opts (d.inner ctx.cfg) (0::path) d.parameters := by
  have seen : StatementAudit.Hoistable.Seen n d.parameters (d.inner ctx.cfg).strict := by
    refine ⟨_,occurrence_append found (param_occurrence d),fun rest => ?_⟩
    rw [List.append_assoc]
    exact (param_path found query rest).trans (by rw [Bool.or_comm]; rfl)
  exact StatementAudit.Hoistable.for_layout ok mod good.1 (by decide) seen (parameter_names checked) more

end Ecma262.Runtime.ExpressionCoverage.Functions
