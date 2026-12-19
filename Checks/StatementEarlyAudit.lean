import Ecma262.Grammar.StatementEarlyAudit
import Ecma262.Runtime.SourceTest

namespace Checks.StatementEarlyAudit
open Ecma262 Grammar SourceCode Grammar.StatementEarlyAudit
open Runtime.SourceTest
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def source (input : String) : Source :=
  input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

private def allowed (entry : Entry) (text : String) (f : Features) : Bool :=
  (checkTree entry (fun _ => true) f (source text)).isSome

theorem allowed_iff (entry : Entry) (text : String) (f : Features) :
    allowed entry text f = true ↔ ∃ n, Accepted entry f (source text) n := by
  simp [allowed,Option.isSome_iff_exists,check_some]

private def web : Features := { annexB := true, callTargets := true, catchVariables := true }
private def script (text : String) (f : Features := {}) := allowed .script text f

-- Pending labels promote only at the immediately labelled loop.
#guard script "a:b:while(x)switch(y){default:continue a;case 1:continue b;}"
#guard !script "a:switch(y){default:while(x)continue a;}"
#guard !script "a:{while(x)continue a;}"
#guard script "a:{while(x)break a;}"
#guard !script "a:{break;}"
#guard !script "a:{\\u0061:;}"
#guard script "a:;\\u0061:;"
#guard script "a:while(x){try{break;}catch(e){continue a;}finally{break a;}}"

-- Function and static initialization boundaries discard outer targets.
#guard !script "a:while(x){function f(){break a;}}"
#guard !script "a:while(x){class C{static{continue a;}}}"
#guard script "a:while(x){class C{static{a:while(y)continue a;}}}"
#guard !script "switch(x){default:(()=>{break;});}"

-- Catch relaxation is independent of lexical mode and other web options.
#guard !script "try{}catch(x){{var x;}}" { annexB := true }
#guard script "'use strict';try{}catch(x){{var x;}}" { catchVariables := true }
#guard !script "try{}catch([x]){{var x;}}" web
#guard !script "try{}catch({x,y:x}){}" web
#guard !script "try{}catch(x){let x;}" web
#guard script "try{}catch(x){{let x;}}" web
#guard allowed .module "try{}catch(x){var x;}" web
#guard !allowed .module "try{}catch(x){var x;}" {}

-- Shared case scope, including the clauses beyond default.
#guard !script "switch(x){case 0:function f(){}default:case 1:function f(){}}"
#guard script "switch(x){case 0:function f(){}default:case 1:function f(){}}" web
#guard !script "switch(x){case 0:function f(){}default:case 1:function* f(){}}" web
#guard !script "switch(x){case 0:function f(){}default:case 1:let f;}" web
#guard !script "switch(x){case 0:function f(){}default:case 1:{var f;}}" web
#guard !script "'use strict';switch(x){case 0:function f(){}default:function f(){}}" web
#guard !script "switch(x){default:using a=x;}"
#guard script "switch(x){default:{using a=x;}}"
#guard !script "using x=y;"
#guard allowed .module "using x=y;" {}

-- Top-level functions are var-scoped in scripts and lexical in modules.
#guard script "function f(){} var f;"
#guard !allowed .module "function f(){} var f;" web
#guard !script "let f;f:function f(){}" web
#guard !script "for(let x;;){if(y){var x;}}"
#guard !script "for(let [x,x] of xs);"
#guard !script "for(const x of xs){var x;}"
#guard script "if(x)function f(){}else function f(){}" web
#guard !script "if(x)label:function f(){}" web

end Checks.StatementEarlyAudit
