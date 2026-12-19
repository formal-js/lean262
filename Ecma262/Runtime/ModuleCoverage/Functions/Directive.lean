module

public import Ecma262.Runtime.ModuleCoverage.Functions.Parameters
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Functions.Directive
open Grammar SourceCode ScriptSyntax ExpressionCoverage AnnexC StatementAudit
open ExpressionCoverage.Functions (Form Inputs)
open ExportAudit (Article Document)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {path : List Nat} {n x : Node} {src : Source}
  {d : Form} {a : Article} {articles : List Article} {i : Nat}

/-- Test only the declaration kind and the shape of its body. All
parameter forms are handled by the generated FormalParameters layout. -/
def inspect (body : Node → Bool) : Node → Bool
  | .production k _ _ xs => Hoistable.kinds.contains k && xs.reverse[1]?.any body
  | _ => false

def function := inspect (FunctionLists.body FunctionLists.Nested.accepts)

def supported := Wrappers.supported function

private theorem old_leaf {test : Node → Bool}
    (keep : ∀ y, test y = true → FunctionLists.body FunctionLists.Nested.accepts y = true)
    (old : inspect test x = true) : function x = true := by
  unfold inspect at old
  split at old
  · rename_i k ts ρ xs
    obtain ⟨m,body⟩ := Bool.and_eq_true_iff.mp old
    refine Bool.and_eq_true_iff.mpr ⟨m,?_⟩
    change xs.reverse[1]?.any (FunctionLists.body FunctionLists.Nested.accepts) = true
    cases h : xs.reverse[1]? with
    | none => rw [h] at body; contradiction
    | some b => rw [h] at body; exact keep b body
  · contradiction

private theorem extends_test {test : Node → Bool}
    (keep : ∀ y, test y = true → FunctionLists.body FunctionLists.Nested.accepts y = true)
    (old : Wrappers.supported (inspect test) x = true) : supported x = true := by
  have hoist (z : Node) (pass : Wrappers.hoist (inspect test) z = true) :
      Wrappers.hoist function z = true := by
    unfold Wrappers.hoist at pass
    split at pass
    · exact old_leaf keep pass
    · contradiction
  have declaration (z : Node) (pass : Wrappers.declaration (inspect test) z = true) :
      Wrappers.declaration function z = true := by
    unfold Wrappers.declaration at pass
    split at pass
    · exact hoist _ pass
    · contradiction
  unfold Wrappers.supported at old
  split at old
  · exact declaration _ old
  · exact declaration _ old
  · exact hoist _ old
  · contradiction

/-- The translation extends the earlier directive and parameter tests
on plain declarations, named exports and both forms of default export. -/
theorem includes_directives
    (old : Wrappers.supported (inspect ExpressionCoverage.Directive.body) x = true) :
    supported x = true :=
  extends_test (fun _ h => FunctionLists.Nested.included (FunctionLists.includes_series h)) old

theorem includes (old : Parameters.supported x = true) : supported x = true :=
  extends_test (test := FunctionBody.simple)
    (fun _ h => FunctionLists.Nested.included (FunctionLists.includes_series (ExpressionCoverage.Directive.old h))) old

theorem test_form (d : Form) :
    function (decl d) = FunctionLists.body FunctionLists.Nested.accepts d.body := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> rfl

/-- Module code supplies inherited strictness for parameter initializers,
lexical declarations and all statement operands. The local directive, if
present, is still compiled in place. The body compiler establishes the
lexical and var names of the entire list and uses the kind's tail flag. -/
theorem inputs (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some (decl d)) (static : Checks (Expressions.context r opts) d)
    (supply : Operands.Supply r opts n) (test : function (decl d) = true) (base : List Nat) :
    ∃ program, Inputs (Expressions.context r opts) base d program := by
  have atParams := occurrence_append found (params_occurrence d)
  have atBody := occurrence_append found (body_occurrence d)
  have h : ParameterOperands.Supply (Expressions.context r opts) n :=
    ParameterOperands.supply ok.parsed (.self _) (fun y loc => supply y loc.position) rfl
  have args := ParameterOperands.layout h static.layout.params ⟨_,atParams⟩
    (Expressions.valid ok atParams) (0::base)
  rw [test_form] at test
  have inner : Within n d.body := ⟨_,atBody⟩
  obtain ⟨program,done,lex,vars,brk,cont⟩ := FunctionLists.compile_body
    (FunctionLists.Nested.supplied (ExpressionCoverage.Directive.Supply.inherited (ctx := Expressions.context r opts) h)
      (FunctionLists.Nested.moduleSite (path := []) ok rfl Operands.aligned)) inner (Expressions.input ok atBody)
    (FunctionBody.Expression.body_kind d) test (1::base) (d.bodyTail (ModuleBody.cfg r))
  refine ⟨program,?_,by rw [ExpressionCoverage.Functions.Form.inner_of_strict d rfl]; exact done,
    lex,vars,brk,cont⟩
  rw [ExpressionCoverage.Functions.Form.inner_of_strict d rfl]
  exact ModuleParameters.for_layout ok rfl rfl static.layout.params (.head _)
    ⟨_,atParams⟩ (parameter_names static) args

theorem leaf (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) : Wrappers.CompilesAt r opts n function := by
  intro path x found test
  unfold function inspect at test
  split at test
  · have m := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp test).1
    obtain ⟨d,e,layout⟩ := shape (Expressions.input ok found) m
    have pos := found.trans (congrArg some e)
    have static := checks ok pos layout
    have pass : function (decl d) = true := by rw [←e]; exact test
    rw [e]
    intro base tail
    obtain ⟨program,children⟩ := inputs ok pos static supply pass base
    exact ⟨_,compile static children tail,(fields _ _ _).1⟩
  · contradiction

theorem ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (supply : Operands.Supply r opts n) (test : supported a.node = true) :
    Ready r opts i a :=
  Wrappers.ready ok doc member (leaf ok supply) test

end Ecma262.Runtime.ModuleCoverage.Functions.Directive
