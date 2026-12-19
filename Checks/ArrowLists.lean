import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Arrow
import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.ArrowLists
open Ecma262 Grammar Runtime SourceCode ExpressionCoverage Conformance SourceDecision

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def source (s : String) : Source :=
  s.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

inductive Goal where | script | module

def Goal.entry : Goal → Entry
  | .script => .script
  | .module => .module

/-- The arrow is the assignment expression of the initial expression
statement. A ModuleItem adds a step to the Module path. -/
def address (entry : Goal) := List.replicate (match entry with | .script => 8 | .module => 9) 0

def added (entry : Goal) (n : Node) : Bool :=
  (AnnexC.occurrence n (address entry)).any fun x => FunctionLists.arrows x && !Directive.arrows x

def supported (entry : Goal) : Node → Bool :=
  match entry with
  | .script => StatementAudit.Fragment.covers
  | .module => ModuleCoverage.Fragment.covers

def probe (entry : Goal) (features : Features) (s : String) :=
  SourceTest.checkTree entry.entry (fun n => added entry n && supported entry n) features (source s)

def Expanded (entry : Goal) (p : Profile) (s : String) :=
  ∃ n x, Accepted entry.entry p.features (source s) n ∧
    AnnexC.occurrence n (address entry) = some x ∧
    FunctionLists.arrows x = true ∧ Directive.arrows x = false

theorem advance {entry : Goal} {p : Profile} {s : String}
    (test : probe entry p.features s = some true) :
    Expanded entry p s ∧ SourceTest.checkTree entry.entry (supported entry) p.features (source s) = some true := by
  obtain ⟨n,ok,pass⟩ := SourceTest.check_some.mp test
  obtain ⟨site,whole⟩ := Bool.and_eq_true_iff.mp pass
  refine ⟨?_,SourceTest.check_some.mpr ⟨_,ok,whole⟩⟩
  unfold added at site
  cases e : AnnexC.occurrence n (address entry) with
  | none => rw [e] at site; contradiction
  | some x =>
    rw [e] at site
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp site
    exact ⟨n,x,ok,e,yes,by simpa using no⟩

theorem script {p : Profile} {s : String}
    (test : probe .script p.features s = some true) :
    Expanded .script p s ∧ WellTranslated .script p.features (source s) (scripts p) := by
  obtain ⟨new,covered⟩ := advance (p:=p) test
  obtain ⟨_,_,done⟩ := StatementAudit.Fragment.decision (p:=p) covered
  exact ⟨new,done⟩

theorem module {p : Profile} {s : String}
    (test : probe .module p.features s = some true) :
    Expanded .module p s ∧ WellTranslated .module p.features (source s) (modules p) := by
  obtain ⟨new,covered⟩ := advance (p:=p) test
  obtain ⟨_,_,done⟩ := ModuleCoverage.Fragment.decision (p:=p) covered
  exact ⟨new,done⟩

theorem invalid {entry : Goal} {features : Features} {s : String}
    (test : probe entry features s = none) :
    ∀ n, ¬ Accepted entry.entry features (source s) n :=
  SourceTest.check_none.mp test

#guard probe .script {} "x=>{let y=x;var z=y;return z;};" == some true
#guard probe .script {} "x=>{'use strict';const [y]=x;return y;};" == some true
#guard probe .script {} "async x=>{await using f=x;return f;};" == some true
#guard probe .module {} "({x=0})=>{using f=g(x);const {y}=f;return y;};" == some true
#guard probe .module {} "async (x=1)=>{var y=x;await using f=g(y);return await f;};" == some true
#guard probe .script {} "x=>{let x;return x;};" == none
#guard probe .script {} "x=>{var y;const y=1;};" == none
#guard probe .script {} "(x=1)=>{'use strict';let y=x;};" == none
#guard probe .module {} "async x=>{await using f;};" == none

end Checks.ArrowLists
