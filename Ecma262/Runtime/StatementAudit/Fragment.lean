module

public import Ecma262.Runtime.StatementAudit.Flow
public import Ecma262.Runtime.StatementAudit.Hoistable.Directive
public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Declarations
public import Ecma262.Runtime.StatementAudit.Hoistable.LabelledReturns
public import Ecma262.Runtime.StatementAudit.Hoistable.Returns
public import Ecma262.Runtime.ExpressionCoverage.Classes.Fields.Declarations
public import Ecma262.Runtime.StatementAudit.LabelledCore
public import Ecma262.Runtime.StatementAudit.ForLoopsCore
public import Ecma262.Runtime.StatementAudit.Conditional.ArmsCore
public import Ecma262.Runtime.StatementAudit.SwitchCore
public import Ecma262.Runtime.StatementAudit.ExceptionsCore
public import Ecma262.Runtime.StatementAudit.BindingPatterns
public import Ecma262.Runtime.StatementAudit.ClassesCore
public import Ecma262.Runtime.StatementAudit.Hoistable.Core
public import Ecma262.Runtime.StatementAudit.BlocksCore
public import Ecma262.Runtime.StatementAudit.DirectTest
public import Ecma262.Runtime.StatementAudit.Core
public import Ecma262.Runtime.StatementAudit.BindingsCore
public import Ecma262.Runtime.StatementAudit.BodiesCore

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Fragment
open Grammar ScriptSyntax SourceCode
open ExpressionCoverage (core Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r : Realm} {opts : Options} {n x y : Node} {k : NT} {s : Site} {src : Source}

def item (k : NT) (x : Node) : Bool :=
  match k with
  | .EmptyStatement | .DebuggerStatement | .ExpressionStatement | .ThrowStatement => true
  | .VariableStatement | .LexicalDeclaration => true
  | .BlockStatement => Blocks.simpleTree x
  | .IfStatement => Conditional.arms x
  | .SwitchStatement => Switch.simpleTree x
  | .TryStatement => Exceptions.simpleTree x
  | .WithStatement | .DoWhileStatement | .WhileStatement => Bodies.simpleBody x
  | .ForStatement | .ForInOfStatement => ForLoops.simpleTree x
  | .LabelledStatement => Labelled.covered x || Hoistable.Directive.simpleLabel x
  | .FunctionDeclaration | .GeneratorDeclaration | .AsyncFunctionDeclaration
  | .AsyncGeneratorDeclaration => Hoistable.Directive.simpleTree x
  | .ClassDeclaration => true
  | _ => false

/-- A syntactic sufficient condition for total translation. All operands
are checked, including unreachable branches and deferred evaluations. -/
def covers (n : Node) := ExpressionCoverage.Script.covers n && Flow.direct item n

theorem outstanding (ok : Accepted .script (sourceFeatures r opts) src n) (test : covers n = true) :
    Outstanding r opts n := by
  obtain ⟨expr,items⟩ := Bool.and_eq_true_iff.mp test
  have clean := ExpressionCoverage.Script.supply ok expr
  intro y s k req m
  have loc : Within n s.tree := ⟨_,req.occurrence⟩
  have all : pending = [.BlockStatement,.VariableStatement,.ExpressionStatement,.IfStatement,
      .WithStatement,.LabelledStatement,.ThrowStatement,.TryStatement,.SwitchStatement,
      .DoWhileStatement,.WhileStatement,.ForStatement,.ForInOfStatement,.LexicalDeclaration,
      .ClassDeclaration,.FunctionDeclaration,.GeneratorDeclaration,.AsyncFunctionDeclaration,
      .AsyncGeneratorDeclaration] := rfl
  rcases (Flow.cases_at req items).symm with extra|good
  · by_cases simple : k ∈ simpleKinds
    · have kind : k = .ExpressionStatement ∨ k = .ThrowStatement := by
        have cases : ∀ j ∈ pending, j ∈ simpleKinds → j = .ExpressionStatement ∨ j = .ThrowStatement :=
          by decide
        exact cases k m simple
      rw [Need,ite_eq_left simple]
      exact req.expression ok kind (expressions_with clean loc)
    · rw [Need,ite_eq_right simple]
      exact Flow.local_at ok expr req extra
  simp only [all,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Blocks.local_with ok req rfl clean good
  · exact Bindings.local_of_ready ok req (.inl rfl) (Bindings.patterns_within
      (Bindings.declarationInput ok req) loc (BindingPatterns.aligned ok.parsed (.self _))
      (fun _ pos => clean.typed pos (by decide) (by decide)))
  · exact req.expression ok (.inl rfl) (expressions_with clean loc)
  · exact Conditional.local_of_typed ok req rfl (Conditional.with_blocks ok clean (Conditional.target req) good)
  · exact Bodies.local_with ok req (by decide) clean good
  · rcases Bool.or_eq_true_iff.mp good with ordinary|function
    · exact Labelled.local_with ok req rfl clean ordinary
    · exact Hoistable.Directive.labelled_ready ok req rfl (ExpressionCoverage.Script.directive_supply ok expr) function
  · exact req.expression ok (.inr rfl) (expressions_with clean loc)
  · exact Exceptions.local_with ok req rfl clean good
  · exact Switch.local_core ok req clean good
  · exact Bodies.local_with ok req (by decide) clean good
  · exact Bodies.local_with ok req (by decide) clean good
  · exact ForLoops.local_core ok req (.inl rfl) clean good
  · exact ForLoops.local_core ok req (.inr rfl) clean good
  · exact Bindings.local_of_ready ok req (.inr rfl) (Bindings.patterns_within
      (Bindings.declarationInput ok req) loc (BindingPatterns.aligned ok.parsed (.self _))
      (fun _ pos => clean.typed pos (by decide) (by decide)))
  · have inside := ExpressionCoverage.Script.class_support ok expr loc (.inr req.tag)
    exact ExpressionCoverage.Classes.Methods.declaration_of_methods ok req rfl inside
      (ExpressionCoverage.Script.strict_methods ok expr loc (.inr req.tag) inside)
      (ExpressionCoverage.StaticSeries.Resources.blocks (ctx := ExpressionCoverage.script r opts n) (CheckedTree.of_accepted ok) loc rfl inside (ExpressionCoverage.Script.blocks expr loc)
        (.inr req.tag) (ExpressionCoverage.Classes.Methods.alignment ExpressionCoverage.Script.aligned))
  all_goals
    exact Hoistable.Directive.local_ready ok req (by decide)
      (ExpressionCoverage.Script.directive_supply ok expr) good

theorem translated (ok : Accepted .script (sourceFeatures r opts) src n) (test : covers n = true) :
    ∃ body, translatedScript r opts (base r) n = .ok body :=
  translate ok (outstanding ok test)

theorem stored {h : Heap} {id : Nat} (ok : Accepted .script (sourceFeatures r opts) src n)
    (test : covers n = true) (free : h.scripts id = none) (δ : Dispatch) (host : Option Nat) :
    ∃ h', Runs δ h (parseScript r (.points src) host opts) h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨r,n,host⟩ :=
  StatementAudit.stored ok (support ok (reduced ok (outstanding ok test))) free δ host

end Ecma262.Runtime.StatementAudit.Fragment
