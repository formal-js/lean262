import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
import Ecma262.Runtime.SourceDecision

namespace Checks.FunctionSwitchNested
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Runtime.ExpressionCoverage Runtime.ExpressionCoverage.FunctionLists

set_option maxRecDepth 24000
set_option maxHeartbeats 4600000

/-- The strengthened proof discharges the original function-body
interface for either incoming tail flag and either loop context. -/
theorem statement {ctx : Context} {root : Node} {ts : Grammar.Stream} {ρ : Env}
    {xs : List Node} {inside : Bool} (s : ParameterOperands.Supply ctx root)
    (checks : StaticSeries.Checked root)
    (loc : Within root (.production .Statement ts ρ xs))
    (valid : Valid ctx (.production .Statement ts ρ xs))
    (test : Flow.tree inside (.production .Statement ts ρ xs) = true)
    (path : List Nat) (tail : Bool) :
    Flow.Branch ctx inside (.production .Statement ts ρ xs) path tail ∧
      Jumps.Safe inside (.production .Statement ts ρ xs) :=
  ⟨Flow.compile_tree s checks loc valid test path tail,Flow.safe test⟩

private def covered (x : Node) : Bool :=
  x.contains .SwitchStatement && x.fold fun y results =>
    match y with
    | .production .FunctionBody _ _
        [.production .FunctionStatementList _ _ [list]] => Flow.tree false list && results.all id
    | _ => results.all id

private def check (s : String) : Option Bool :=
  let src : Source := s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩
  match SourceDecision.totalAccepted .script {} src with
  | .yes x _ => some (covered x)
  | .no _ => none

#guard check "function f(){switch(x){case 0:{break;}}}" == some true
#guard check "function f(){switch(x){default:try{break;}finally{g();}}}" == some true
#guard check "function f(){switch(x){case 0:try{g();}catch(e){if(e)break;}finally{h();}}}" == some true
#guard check "function f(){switch(x){case 0:if(a){let b;try{f();}finally{break;}}}}" == some true
#guard check "function f(){while(x)switch(y){default:try{continue;}finally{break;}}}" == some true
#guard check "function f(){switch(x){default:try{continue;}finally{break;}}}" == none
#guard check "function f(){switch(x){default:{break;}}break;}" == none

end Checks.FunctionSwitchNested
