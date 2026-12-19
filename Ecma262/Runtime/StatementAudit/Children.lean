module

public import Ecma262.Runtime.StatementAudit.Expression
public import Ecma262.Runtime.StatementAudit.BlocksNested
public import Ecma262.Runtime.StatementAudit.Conditional.Nested
public import Ecma262.Runtime.StatementAudit.Bindings
public import Ecma262.Runtime.StatementAudit.Hoistable.Empty
public import Ecma262.Runtime.StatementAudit.Bodies
public import Ecma262.Runtime.StatementAudit.LabelledPlain
public import Ecma262.Runtime.StatementAudit.Exceptions
public import Ecma262.Runtime.StatementAudit.Switch
public import Ecma262.Runtime.StatementAudit.Classes
public import Ecma262.Runtime.StatementAudit.ForLoops

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar SourceCode ScriptSyntax

variable {r : Realm} {opts : Options} {n y : Node} {s : Site} {k : NT}

/-- The remaining premises are about descendants of a direct item.
There is no default assumption of successful translation at the item
itself. An unclassified pending kind would make the reduction fail. -/
def Children (r : Realm) (opts : Options) (n y : Node) (s : Site) (k : NT) : Prop :=
  match k with
  | .ExpressionStatement | .ThrowStatement => ExprChildren r opts n s
  | .BlockStatement => Blocks.NestedReady r opts n y s k
  | .VariableStatement | .LexicalDeclaration => Bindings.Ready r opts n y s k
  | .IfStatement => Conditional.NestedReady r opts n y s k
  | .WithStatement | .DoWhileStatement | .WhileStatement => Bodies.Ready r opts n y s k
  | .LabelledStatement => Labelled.Ready r opts n y s k
  | .TryStatement => Exceptions.Ready r opts n y s k
  | .SwitchStatement => Switch.ReducedReady r opts n s
  | .ForStatement | .ForInOfStatement => ForLoops.Ready r opts n y s k
  | .ClassDeclaration => Classes.ChildrenReady r opts n y s k
  | .FunctionDeclaration | .GeneratorDeclaration | .AsyncFunctionDeclaration
  | .AsyncGeneratorDeclaration => Hoistable.OperandsReady r opts n y s k
  | _ => False

theorem reduce_item (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (m : k ∈ pending) (children : Children r opts n y s k) :
    Need r opts (config r (base r) n) y s k := by
  have all : pending = [.BlockStatement,.VariableStatement,.ExpressionStatement,.IfStatement,
      .WithStatement,.LabelledStatement,.ThrowStatement,.TryStatement,.SwitchStatement,
      .DoWhileStatement,.WhileStatement,.ForStatement,.ForInOfStatement,.LexicalDeclaration,
      .ClassDeclaration,.FunctionDeclaration,.GeneratorDeclaration,.AsyncFunctionDeclaration,
      .AsyncGeneratorDeclaration] := rfl
  simp only [all,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Blocks.local_of_nested ok req rfl children
  · exact Bindings.local_of_ready ok req (.inl rfl) children
  · exact req.expression ok (.inl rfl) children
  · exact Conditional.local_of_nested ok req rfl children
  · exact Bodies.local_of_ready ok req (by decide) children
  · exact Labelled.local_of_ready ok req rfl children
  · exact req.expression ok (.inr rfl) children
  · exact Exceptions.local_of_ready ok req rfl children
  · exact Switch.local_of_reduced ok req children
  · exact Bodies.local_of_ready ok req (by decide) children
  · exact Bodies.local_of_ready ok req (by decide) children
  · exact ForLoops.local_of_ready ok req (.inl rfl) children
  · exact ForLoops.local_of_ready ok req (.inr rfl) children
  · exact Bindings.local_of_ready ok req (.inr rfl) children
  · exact Classes.local_of_children ok req rfl children
  all_goals exact Hoistable.local_of_operands ok req (by decide) children

def ChildSupport (r : Realm) (opts : Options) (n : Node) :=
  ∀ y s k, Request r n y s k → k ∈ pending → Children r opts n y s k

theorem outstanding (ok : Accepted .script (sourceFeatures r opts) src n)
    (children : ChildSupport r opts n) : Outstanding r opts n :=
  fun y s k req m => reduce_item ok req m (children y s k req m)

theorem translation_of_children (ok : Accepted .script (sourceFeatures r opts) src n)
    (children : ChildSupport r opts n) :
    ∃ body, translatedScript r opts (base r) n = .ok body :=
  translate ok (outstanding ok children)

end Ecma262.Runtime.StatementAudit
