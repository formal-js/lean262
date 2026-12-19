module

public import Ecma262.Runtime.ExpressionCoverage.Arrow.Parameters
public import Ecma262.Runtime.StatementAudit.Hoistable.Empty

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrow
open Grammar ArrowAudit ParameterAudit

variable {ctx : Context} {x head params body : Node} {k : NT} {ts l u : Stream}
    {ρ : Env} {f : Frame} {async : Bool} {cfg : Config} {path : List Nat}

/-- Identifier parameters and an expression or empty block. This
includes both forms of async parameter list and identifier rest. -/
def simpleBody (body : Node) : Bool :=
  match body.children with
  | [.production .ExpressionBody ..]
  | [_,.production .FunctionBody _ _ [.production .FunctionStatementList _ _ []],_]
  | [_,.production .AsyncFunctionBody _ _ [.production .FunctionBody _ _
      [.production .FunctionStatementList _ _ []]],_] => true
  | _ => false

def plain (x : Node) : Bool :=
  match x.children with
  | [head,_,body] | [_,head,_,body] =>
    !head.contains .Initializer && !head.contains .BindingPattern && simpleBody body
  | _ => false

theorem plain_fields (yes : plain x = true) (form : Shape k x head params body) :
    head.contains .Initializer = false ∧ head.contains .BindingPattern = false ∧
      simpleBody body = true := by
  cases form <;> simpa [plain,Node.children,and_assoc] using yes

theorem empty_block (yes : simpleBody (block async ts ρ l f u) = true) :
    ∃ code, Block ctx cfg path async (f.node (blockGoal async)) code := by
  cases async <;>
    simp only [simpleBody,block,bodyGoal,blockGoal,Node.children,Frame.node] at yes
  all_goals
    split at yes <;> try contradiction
    all_goals
      rename_i eq
      simp at eq
    all_goals
      rw [Frame.node,eq.2.1.2.2]
      exact ⟨{code := .empty},rfl,rfl,rfl,rfl,rfl⟩

end Ecma262.Runtime.ExpressionCoverage.Arrow
