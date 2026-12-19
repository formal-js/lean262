import Ecma262.Runtime.StatementAudit.Hoistable.Directive
import Ecma262.Runtime.StatementAudit.Hoistable.Parameters.Labelled
import Ecma262.Runtime.StatementAudit.DirectTest
import Ecma262.Runtime.SourceTest

namespace Checks.HoistableDirective
open Ecma262 Grammar Runtime SourceCode ScriptSyntax StatementAudit

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def item (k : NT) (x : Node) : Bool :=
  if k = .LabelledStatement then Hoistable.Directive.simpleLabel x
  else decide (k ∈ Hoistable.kinds) && Hoistable.Directive.simpleTree x

def earlier (k : NT) (x : Node) : Bool :=
  if k = .LabelledStatement then Hoistable.Parameters.simpleLabel x
  else Hoistable.Parameters.simpleTree x

/-- At least one top-level item must use the new support. -/
def extension (n : Node) := (ExpressionCoverage.Script.covers n && inspect item n) && !inspect earlier n

theorem translated {r : Realm} {opts : Options} {src : Source} {n : Node}
    (ok : Accepted .script (sourceFeatures r opts) src n) (new : extension n = true) :
    ∃ body, translatedScript r opts (base r) n = .ok body := by
  obtain ⟨expr,items⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp new).1
  have supply := ExpressionCoverage.Script.directive_supply ok expr
  apply StatementAudit.translate ok
  intro y s k req _
  have yes := req.inspect_item items
  unfold item at yes
  split at yes
  · subst k
    exact Hoistable.Directive.labelled_ready ok req rfl supply yes
  · obtain ⟨m,test⟩ := Bool.and_eq_true_iff.mp yes
    have kind := of_decide_eq_true m
    have apart : ∀ j ∈ Hoistable.kinds, j ∉ simpleKinds := by decide
    rw [Need, ite_eq_right (apart k kind)]
    exact Hoistable.Directive.local_ready ok req kind supply test

def source (s : String) : Source := s.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

def read (s : String) (browser := false) := SourceTest.checkTree .script extension
  {annexB := browser, callTargets := browser, catchVariables := browser} (source s)

theorem source_translated {r : Realm} {s : String} {browser : Bool} (test : read s browser = some true) :
    let realm := {r with browser}
    ∃ n body, Accepted .script (sourceFeatures realm {}) (source s) n ∧
      translatedScript realm {} (base realm) n = .ok body := by
  intro realm
  obtain ⟨n,ok,h⟩ := SourceTest.check_some.mp test
  have good : Accepted .script (sourceFeatures realm {}) (source s) n := by
    cases browser <;> exact ok
  obtain ⟨body,run⟩ := translated good h
  exact ⟨n,body,good,run⟩

#guard read "function f(x){'use strict'; return x;}" == some true
#guard read "function* f(a){'first'; 'use strict'; debugger; yield a;}" == some true
#guard read "async function f(){\"use strict\"; return await 1;}" == some true
#guard read "async function* f(){'use strict'; throw 1;}" == some true
#guard read "a:b:function f(){'use strict'; return this;}" true == some true
#guard read "function f(a=1){'use strict';}" == none
#guard read "function f([a]){'use strict';}" == none
#guard read "function f(...a){'use strict';}" == none
#guard read "function f(a,a){'use strict';}" == none
#guard read "function f(a=1){'use\\x20strict'; return a;}" == some false
#guard read "function f(a=1){0; 'use strict'; return a;}" == some false

-- The same compiler obligations cover scope-bearing statement lists,
-- in inherited and locally enabled strict mode and behind labels.
#guard read "function f({x}){var y=x;let z=y;return z;}" == some true
#guard read "function* f(){let x=yield 1;return x;}" == some true
#guard read "async function f(){const x=await g();return x;}" == some true
#guard read "async function* f(){var x=1; yield x;}" == some true
#guard read "a:b:function f(){'use strict';let x=2;return x;}" true == some true
#guard read "function f(x){let x;}" == none
#guard read "function f(){var x;const x=0;}" == none
#guard read "function f(){'use strict';let eval;}" == none

#guard read "function f(){using v=g();return v;}" == some true
#guard read "async function f(){await using v=g();}" == some true
#guard read "a:function f(){'use strict';using x=y;}" true == some true
#guard read "function f(){using x=g();let x;}" == none

end Checks.HoistableDirective
