import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.FunctionMixed
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

inductive Goal where | script | module

def read (s : String) (entry := Goal.script) :=
  let src : Source := s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩
  match entry with
  | .script => StatementAudit.Fragment.checkSource {} src
  | .module => ModuleCoverage.Fragment.checkSource {} src

#guard read "let f=a=>{for(let x of a)if(x)return x;return null;};" == some true
#guard read "function f(a){try{for(var x in a){if(x)break;}}finally{g();}return x;}" == some true
#guard read "function f(){for(;;)try{continue;}finally{break;}}" == some true
#guard read "class C{static{for(let i=0;i<3;i++)this.x=i;}}" == some true
#guard read "function f(){for(using x=g();;)return x;}" .module == some true
#guard read "export default async function(a){for await(const v of a){if(v)return v;}}" .module == some true
#guard read "while(x)switch(y){case 0:continue;default:try{break;}finally{f();}}" .module == some true
#guard read "function f(){{let v;try{for(var v of a);}finally{}}}" == none
#guard read "function f(){try{}catch({e}){let e;}}" == none
#guard read "function f(a){for await(const v of a)return v;}" == none

#guard read "function f(x){switch(x){case 1:if(x)break;default:return x;}}" == some true
#guard read "function f(x){while(x)switch(x){case 1:continue;default:return x;}}" == some true
#guard read "function f(x){switch(x){default:continue;}}" == none
#guard read "function f(x){switch(x){case 1:let x;default:let x;}}" == none

end Checks.FunctionMixed
