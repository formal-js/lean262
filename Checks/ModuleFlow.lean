import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.ModuleFlow
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def source (s : String) : Source :=
  s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩

private def flow (s : String) := SourceTest.checkTree .module
  (fun n => ModuleCoverage.Operands.covers n && (ModuleBody.items n).all ModuleCoverage.Flow.supported)
  {} (source s) 200000

#guard flow "while(x){try{if(y)continue;var a;}finally{z();}}" == some true
#guard flow "switch(x){case 2:{let y=x;if(y)break;}default:z();}" == some true
#guard flow "for await(let x of xs){if(x){await f(x);}else break;}" == some true
#guard flow "try{throw 1;}catch(x){for(let i=0;i<x;i++){f(i);}}" == some true
#guard flow "switch(x){case 2:if(x)continue;}" == none
#guard ModuleCoverage.Fragment.checkSource {}
  (source "import {xs} from 'a';for(const x of xs){if(x){f(x);continue;}}export {xs};") == some true

end Checks.ModuleFlow
