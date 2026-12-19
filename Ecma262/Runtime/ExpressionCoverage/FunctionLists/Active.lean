module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists
open Grammar
def basic : Family := ⟨Conditions.direct,Conditions.supplied,Conditions.item_closed⟩

def active := Iteration.family.union Flow.family

theorem includes_basic (x : Node) (h : basic.accepts x = true) : active.accepts x = true :=
  Bool.or_eq_true_iff.mpr (.inl (Iteration.includes x h))

theorem prior {x : Node} (test : body direct x = true) : body active.accepts x = true :=
  Family.extend_body includes_basic (Conditions.old test)

theorem includes_series {x : Node} (test : Directive.body x = true) : body active.accepts x = true :=
  prior (old test)

end Ecma262.Runtime.ExpressionCoverage.FunctionLists
