module

public import Ecma262.Runtime.ModuleCoverage.Functions.Compiler
public import Ecma262.Runtime.ModuleCoverage.Expressions.Items

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Functions
open Grammar SourceCode ScriptSyntax ExpressionCoverage AnnexC StatementAudit
open ExpressionCoverage.Functions (Form Inputs)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {path : List Nat} {n x : Node} {src : Source}
  {d : Form} {k : NT} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

/-- The last six children of each declaration are the parenthesized
parameters and braced body, independently of its name and keywords. -/
def function : Node → Bool
  | .production k _ _ xs => Hoistable.kinds.contains k &&
      xs.reverse[4]?.any (fun params => xs.reverse[1]?.any
        (Hoistable.Returns.checkParts params))
  | _ => false

theorem test_form (d : Form) : function (decl d) = true ↔
    d.parameters.contains .BindingPattern = false ∧ d.parameters.contains .Initializer = false ∧
      FunctionBody.simple d.body = true ∧ core d.body = true := by
  have eq : function (decl d) = Hoistable.Returns.checkParts d.parameters d.body := by
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> rfl
  rw [eq]
  simp only [Hoistable.Returns.checkParts,Bool.and_eq_true_iff,Bool.not_eq_true',and_assoc]

def bodySlot (d : Form) := d.index + d.name.toList.length + 4

theorem body_occurrence (d : Form) :
    occurrence (decl d) [bodySlot d] = some d.body :=
  by rcases d with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> rfl

theorem params_occurrence (d : Form) : occurrence (decl d) [d.slot] = some d.parameters :=
  ExpressionCoverage.Functions.param_occurrence d

/-- The same declaration compilation applies whether translation of
the child expressions follows from a local test or from induction on
all descendants of the enclosing module. -/
theorem inputs_of (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some (decl d)) (static : Checks (Expressions.context r opts) d)
    (body : FunctionBody.simple d.body = true)
    (expr : FunctionBody.Expressions (Expressions.context r opts) d.body)
    (base : List Nat)
    (args : Hoistable.operands r opts (ModuleBody.cfg r) (0::base) d.parameters) :
    ∃ program, Inputs (Expressions.context r opts) base d program := by
  have atBody := Expressions.input ok (occurrence_append found (body_occurrence d))
  obtain ⟨program,compiled,lex,vars,brk,cont⟩ := FunctionBody.supported atBody
    (FunctionBody.Expression.body_kind d) body expr
    (1::base) (d.bodyTail (ModuleBody.cfg r))
  refine ⟨program,?_,by rw [ExpressionCoverage.Functions.Form.inner_of_strict d rfl]; exact compiled,
    lex,vars,brk,cont⟩
  rw [ExpressionCoverage.Functions.Form.inner_of_strict d rfl]
  exact ModuleParameters.for_layout ok rfl rfl static.layout.params (.head _)
    ⟨_,occurrence_append found (params_occurrence d)⟩ (parameter_names static) args

theorem inputs (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some (decl d)) (static : Checks (Expressions.context r opts) d)
    (test : function (decl d) = true) (base : List Nat) :
    ∃ program, Inputs (Expressions.context r opts) base d program := by
  obtain ⟨pattern,init,body,clean⟩ := (test_form d).mp test
  exact inputs_of ok found static body
    (fun _ loc => core_typed clean loc.position (by decide) (by decide))
    base (Hoistable.tree_operands init pattern)

/-- The compiler receives the module item address, not the grammar
occurrence. Quantifying over both permits stripping each wrapper using
the compiler's own child address and tail propagation. -/
def Compiles (r : Realm) (opts : Options) (x : Node) :=
  ∀ base tail, ∃ b, LoopAudit.compile r opts x base (ModuleBody.cfg r) tail = .ok (.body b) ∧ Good b

theorem leaf (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some x) (test : function x = true) :
    Compiles r opts x := by
  unfold function at test
  split at test
  · have m := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp test).1
    obtain ⟨d,e,layout⟩ := shape (Expressions.input ok found) m
    have static := checks ok (found.trans (congrArg some e)) layout
    intro base tail
    have proof := inputs ok (found.trans (congrArg some e)) static
    rw [e]
    have pass : function (decl d) = true := by rw [←e]; exact test
    obtain ⟨program,children⟩ := proof pass base
    exact ⟨_,compile static children tail,(fields _ _ _).1⟩
  · contradiction

theorem wrap (m : k ∈ wrappers) (compiled : Compiles r opts x) :
    Compiles r opts (.production k ts ρ [x]) := by
  intro base tail
  rw [compile_wrapper m]
  exact compiled _ _

theorem Compiles.statement (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some x) (code : Compiles r opts x) (i : Nat) :
    ModuleCoverage.statement r opts i x := by
  have ready : runtimeCoversReady x = true := by
    have complete := (Expressions.valid ok found).complete
    rw [runtimeCoversReady_eq]
    rwa [Supplemental.normalize_complete complete]
  unfold ModuleCoverage.statement translateBody
  rw [ready]
  exact code [i] (Tail.functionRoot true x)

end Ecma262.Runtime.ModuleCoverage.Functions
