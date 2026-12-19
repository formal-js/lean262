import Ecma262.Runtime.ModuleCoverage.Functions.Directive
import Ecma262.Runtime.SourceTest
import Checks.ModuleFunctionParameters

namespace Checks.ModuleDirectives
open Ecma262 Grammar SourceCode Runtime ScriptSyntax ModuleCoverage

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def covers (n : Node) :=
  Operands.covers n && (ModuleBody.items n).all Functions.Directive.supported

theorem translated {r : Realm} {opts : Options} {src : Source} {n : Node}
    (ok : Accepted .module (sourceFeatures r opts) src n) (test : covers n = true) :
    ∃ code, ModuleBody.compile r n opts = .ok code := by
  obtain ⟨pass,items⟩ := Bool.and_eq_true_iff.mp test
  apply translation ok
  intro articles doc a i member
  have mem : a ∈ articles := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  exact Functions.Directive.ready ok doc member (Operands.supply ok pass)
    (List.all_eq_true.mp items _ (doc.items.symm ▸ List.mem_map_of_mem mem))

/-- With no local directive, default initializers, a destructured
parameter, and a rest pattern remain covered in either default form. -/
theorem mixed (named : Bool) : covers (ModuleFunctionParameters.tree named) = true := by
  obtain ⟨items,pass,_⟩ := ModuleFunctionParameters.supported named
  exact Bool.and_eq_true_iff.mpr ⟨pass,List.all_eq_true.mpr fun a mem =>
    Functions.Directive.includes (List.all_eq_true.mp items a mem)⟩

/-- Test that a module is accepted and newly covered by the extension. -/
def extension (n : Node) :=
  covers n && !(ModuleBody.items n).all Functions.Parameters.supported

def source (s : String) : Source := s.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

def read (s : String) := SourceTest.checkTree .module extension {} (source s)

theorem source_translated {r : Realm} {s : String} (test : read s = some true) :
    let realm := {r with browser := false}
    ∃ n code, Accepted .module {} (source s) n ∧ ModuleBody.compile realm n {} = .ok code := by
  intro realm
  obtain ⟨n,ok,h⟩ := SourceTest.check_some.mp test
  obtain ⟨code,run⟩ := translated (r := realm) (opts := {}) ok (Bool.and_eq_true_iff.mp h).1
  exact ⟨n,code,ok,run⟩

#guard read "function f(a){'use strict'; return a;}" == some true
#guard read "export default function(){'other'; 'use strict'; debugger; return this;}" == some true
#guard read "export async function f(){\"use strict\"; return;}" == some true
#guard read "export default async function*(){'use strict'; throw 1;}" == some true
#guard read "export default function*(x){'use strict'; return x;}" == some true
#guard read "export default function(a=1){'use strict';}" == none
#guard read "export function f({x}){'use strict';}" == none
#guard read "export default function(...p){'use strict';}" == none
#guard read "export function f(a=1){'use\\x20strict'; return a;}" == some false
#guard read "export function f(x,x){return x;}" == none

/-- Isolate the declarations that go beyond the previous directive
test. Acceptance still checks function-local early errors first. -/
def localExtension (n : Node) :=
  covers n && !(ModuleBody.items n).all
    (Functions.Wrappers.supported (Functions.Directive.inspect ExpressionCoverage.Directive.body))

def readLocals (s : String) := SourceTest.checkTree .module localExtension {} (source s)

theorem locals_translated {r : Realm} {s : String} (test : readLocals s = some true) :
    let realm := {r with browser := false}
    ∃ n code, Accepted .module {} (source s) n ∧ ModuleBody.compile realm n {} = .ok code := by
  intro realm
  obtain ⟨n,ok,h⟩ := SourceTest.check_some.mp test
  obtain ⟨code,run⟩ := translated (r := realm) (opts := {}) ok (Bool.and_eq_true_iff.mp h).1
  exact ⟨n,code,ok,run⟩

#guard readLocals "function f(){var a=1,a=2;return a;}" == some true
#guard readLocals "export function f(){'use strict';let x=1;return x;}" == some true
#guard readLocals "export default function*({x}){const [y]=x;yield y;}" == some true
#guard readLocals "export default async function a(v=1){let x=await v;return x;}" == some true
#guard readLocals "export function f(x){let x;}" == none
#guard readLocals "export function f(){const y=1;var y;}" == none
#guard readLocals "export default function(){'use strict';return;}" == some false

#guard readLocals "export function f(){using x=g();return x;}" == some true
#guard readLocals "export default async function*(){await using x=g();yield x;}" == some true
#guard readLocals "export function f(){await using x=g();}" == none
#guard readLocals "export async function f(){await using x;}" == none

end Checks.ModuleDirectives
