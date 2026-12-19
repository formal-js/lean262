import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.BlockDeclarations
open Ecma262 Grammar Runtime

set_option maxRecDepth 16384
set_option maxHeartbeats 4600000

private def web : SourceCode.Features := {annexB := true, callTargets := true, catchVariables := true}

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def script (s : String) (f : SourceCode.Features := {}) :=
  StatementAudit.Fragment.checkSource f (source s)
private def mod (s : String) := ModuleCoverage.Fragment.checkSource web (source s)

#guard script "{function f(){return 1;}f();}" == some true
#guard script "if(x){class C{}new C();}" == some true
#guard script "for(;;){function* g(){yield x;}if(g())break;}" == some true
#guard script "function f(){while(x){async function g(){return y;}return g();}}" == some true
#guard script "function f(){a:{class A{m(){{class B{}return B;}}}break a;}}" == some true
#guard script "let f=()=>{try{class C{}return C;}finally{function g(){}g();}};" == some true
#guard script "{function g(){return 2;}g();}" web == some true
#guard mod "export let x=0;{function f(){return 1;}x=f();}" == some true
#guard mod "for(const x of xs){class C{m(){return x;}}f(C);}" == some true
#guard script "{function f(){}let f;}" == none
#guard script "{class C{}var C;}" == none
#guard script "'use strict';{function f(){}function f(){}}" web == none

end Checks.BlockDeclarations
