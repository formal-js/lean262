module

public import Ecma262.Runtime.ModuleCoverage.Functions
public import Ecma262.Runtime.ModuleCoverage.Operands
public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Layout

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Functions.Parameters
open Grammar SourceCode ScriptSyntax ExpressionCoverage AnnexC StatementAudit
open ExpressionCoverage.Functions (Form Inputs)
open ExportAudit (Article Document)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {path : List Nat} {n x : Node} {src : Source}
  {d : Form} {a : Article} {articles : List Article} {i : Nat}

/-- Test only the declaration kind and the shape of its body. All
parameter forms are handled by the generated FormalParameters layout. -/
def function : Node → Bool
  | .production k _ _ xs => Hoistable.kinds.contains k && xs.reverse[1]?.any FunctionBody.simple
  | _ => false

def supported := Wrappers.supported function

private theorem old_leaf (old : ModuleCoverage.Functions.function x = true) :
    function x = true := by
  unfold ModuleCoverage.Functions.function at old
  split at old
  · rename_i k ts ρ xs
    have pass := Bool.and_eq_true_iff.mp old
    refine Bool.and_eq_true_iff.mpr ⟨pass.1,?_⟩
    have body := pass.2
    cases p : xs.reverse[4]? <;> cases b : xs.reverse[1]? <;>
      simp [p,b,Hoistable.Returns.checkParts] at body <;> try contradiction
    exact body.1.2
  · contradiction

/-- Dropping the local expression and parameter restrictions preserves
the original syntax fragment for every article, even before parsing. -/
theorem includes (old : ModuleCoverage.Functions.supported x = true) : supported x = true := by
  have hoist (z : Node) (pass : ModuleCoverage.Functions.hoist z = true) :
      Wrappers.hoist function z = true := by
    unfold ModuleCoverage.Functions.hoist Wrappers.hoist at pass
    split at pass
    · exact old_leaf pass
    · contradiction
  have declaration (z : Node) (pass : ModuleCoverage.Functions.declaration z = true) :
      Wrappers.declaration function z = true := by
    unfold ModuleCoverage.Functions.declaration Wrappers.declaration at pass
    split at pass
    · exact hoist _ pass
    · contradiction
  unfold ModuleCoverage.Functions.supported Wrappers.supported at old
  split at old
  · exact declaration _ old
  · exact declaration _ old
  · exact hoist _ old
  · contradiction

theorem test_form (d : Form) : function (decl d) = FunctionBody.simple d.body := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> rfl

/-- Strictness is inherited from the module even if this function has
no directive. Therefore both parameter initializers and the return
expression can use the module's supply at their actual source positions. -/
theorem inputs (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some (decl d)) (static : Checks (Expressions.context r opts) d)
    (supply : Operands.Supply r opts n) (test : function (decl d) = true) (base : List Nat) :
    ∃ program, Inputs (Expressions.context r opts) base d program := by
  have atParams := occurrence_append found (params_occurrence d)
  have atBody : Within n d.body := ⟨_,occurrence_append found (body_occurrence d)⟩
  have h : ParameterOperands.Supply (Expressions.context r opts) n :=
    ParameterOperands.supply ok.parsed (.self _) (fun y loc => supply y loc.position) rfl
  have args := ParameterOperands.layout h static.layout.params ⟨_,atParams⟩
    (Expressions.valid ok atParams) (0::base)
  rw [test_form] at test
  exact inputs_of ok found static test
    (fun y loc => (supply y (atBody.trans loc.position)).get (by decide)) base args

theorem leaf (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) : Wrappers.CompilesAt r opts n function := by
  intro path x found test
  unfold function at test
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

end Ecma262.Runtime.ModuleCoverage.Functions.Parameters
