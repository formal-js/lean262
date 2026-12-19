import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Tree
import Checks.FunctionBodySupport
import Checks.TryAudit
import Ecma262.Runtime.SourceDecision

namespace Checks.FunctionExceptions
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Runtime.ExpressionCoverage Runtime.ExpressionCoverage.FunctionLists
open Checks.ClassSyntax (left right)
open Checks.FunctionBodySupport (tokens value methodCode)
open Checks.TryAudit (tryTok catchTok finallyTok)

set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def arm := left :: (tokens ++ [right])
def caught := catchTok :: arm
def finish := finallyTok :: arm
def pair := tryTok :: (arm ++ caught)
def triple := tryTok :: (arm ++ (caught ++ finish))

local macro "tryRule" span:term : tactic =>
  `(tactic| refine Derivation.call (part := $span) (ts := [])
    (r := ⟨[],[.call .TryStatement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done)

local macro "returning" ts:term : tactic =>
  `(tactic| (
    refine .word (t := left) rfl (.take ?_)
    refine Derivation.call (part := tokens) (ts := right :: $ts) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word rfl .done)
    prefixRule tokens leaving (right :: $ts)
    refine Derivation.call (part := tokens) (ts := right :: $ts)
      (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
      (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
      (by intro p b h; simp at h; obtain ⟨hp,hb⟩ := h; subst p; subst b; rfl) ?_ rfl .done
    exact value (rest := right :: $ts) .done))

def parsed : Parse {} .Statement [.on .Return] triple := by
  tryRule triple
  refine Derivation.call (part := triple) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.word rfl ?_) rfl .done
  refine Derivation.call (part := arm) (ts := caught ++ finish) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl ?_
  · returning (caught ++ finish)
  refine Derivation.call (part := caught) (ts := finish) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl ?_) rfl ?_
  · prefixRule arm leaving finish
    returning finish
  firstRule finish
  refine .word rfl ?_
  firstRule arm
  returning []

def parsedPair : Parse {} .Statement [.on .Return] pair := by
  tryRule pair
  firstRule pair
  refine .word rfl ?_
  refine Derivation.call (part := arm) (ts := caught) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl ?_
  · returning caught
  refine Derivation.call (part := caught) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl ?_) rfl .done
  firstRule arm
  returning []

def withBrowser (r : Realm) (flag : Bool) := {r with browser := flag}

def block (tail : Bool) :=
  StatementAudit.Blocks.result false [{code := .return (methodCode tail)}]

/-- All three return statements contain the very same optional
method call. Exactly the last arm inherits the enclosing tail flag. -/
theorem three_arms (r : Realm) (path : List Nat) (tail : Bool) :
    let x := root parsed
    let arms := Runtime.TryAudit.Arms.both (block false) none (block tail)
    Flow.Exceptions.test x = true ∧ (Flow.Exceptions.lists x).length = 3 ∧
    LoopAudit.compile r {} x path {strict := true} tail = .ok (.body (arms.program (block false))) ∧
    ∀ δ, ReferenceRecords.run δ ((arms.program (block false)).run r) = arms.effect δ r (block false) := by
  refine ⟨rfl,rfl,?_,fun _ => Runtime.TryAudit.run_program trivial⟩
  have eq : r = withBrowser r r.browser := rfl
  rw [eq]
  generalize r.browser = flag
  cases flag <;> cases tail <;> rfl

theorem two_arms (r : Realm) (path : List Nat) (tail : Bool) :
    let x := root parsedPair
    let arms := Runtime.TryAudit.Arms.caught (block tail) none
    Flow.Exceptions.test x = true ∧ (Flow.Exceptions.lists x).length = 2 ∧
    LoopAudit.compile r {} x path {strict := true} tail = .ok (.body (arms.program (block false))) := by
  refine ⟨rfl,rfl,?_⟩
  have eq : r = withBrowser r r.browser := rfl
  rw [eq]
  generalize r.browser = flag
  cases flag <;> cases tail <;> rfl

private def covered (x : Node) : Bool :=
  x.contains .TryStatement && x.fold fun y results =>
    match y with
    | .production .FunctionBody _ _
        [.production .FunctionStatementList _ _ [list]] => Flow.tree false list && results.all id
    | _ => results.all id

private def check (s : String) (catchVariables := false) : Option Bool :=
  let src : Source := s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩
  match SourceDecision.totalAccepted .script {catchVariables} src with
  | .yes x _ => some (covered x)
  | .no _ => none

#guard check "function f(){try{return g();}catch([x]){var y=x;return y;}finally{h();}}" == some true
#guard check "function f(){while(x){try{break;}finally{continue;}}}" == some true
#guard check "function f(){try{throw 1;}catch{try{}finally{;}}}" == some true
#guard check "function f(){try{}catch(x){let x;}}" == none
#guard check "function f(){try{}catch(x){var x;}}" true == some false
#guard check "function f(){try{}catch([x]){var x;}}" true == none

end Checks.FunctionExceptions
