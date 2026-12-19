import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
import Ecma262.Runtime.SourceTest
import Checks.SwitchAudit
import Checks.FunctionBodySupport

namespace Checks.FunctionSwitch
open Ecma262 Ecma262.Grammar Ecma262.Runtime Runtime.ExpressionCoverage.FunctionLists
open Checks.ClassSyntax (left right)
open Checks.ASI (lp rp falsity)
open Checks.LoopAudit (falseExpr)
open Checks.SwitchAudit (kw defT caseT spaced colon single blank withBrowser falseCode)
open Checks.FunctionBodySupport (tokens value methodCode)

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

def selectors := [caseT,spaced,colon]
def middle := defT :: colon :: tokens
def content := left :: (selectors ++ middle ++ selectors ++ [right])
def program := kw :: lp :: falsity :: rp :: content

def parsed : Parse {} .Statement [.on .Return] program := by
  refine Derivation.call (part := program) (ts := [])
    (r := ⟨[],[.call .BreakableStatement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine Derivation.call (part := program) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule program
  refine .word rfl (.word rfl (falseExpr (rest := rp :: content) (.word rfl ?_)))
  refine Derivation.call (part := content) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .word rfl (.take (single (rest := middle ++ selectors ++ [right]) ?_))
  refine Derivation.call (part := middle) (ts := selectors ++ [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.take (single (rest := [right]) (.word rfl .done)))
  refine .word rfl (.word rfl (.take ?_))
  iterate 2 prefixRule tokens leaving (selectors ++ [right])
  refine Derivation.call (part := tokens) (ts := selectors ++ [right])
    (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (by intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl) ?_ rfl .done
  exact value (rest := selectors ++ [right]) .done

#guard Flow.Switch.test (fun _ => false) false (root parsed)
#guard (Flow.Switch.branches (root parsed)).length == 1

def plan (tail : Bool) : Runtime.SwitchAudit.Plan :=
  ⟨[(falseCode,blank)],some (ScriptBody.list [{code := .return (methodCode tail)}],
    [(falseCode,blank)])⟩

/-- The default is between two case groups. Its return call inherits
the enclosing strict function's tail flag for every path and realm. -/
theorem returned (r : Realm) (path : List Nat) (tail : Bool) :
    let x := root parsed
    LoopAudit.compile r {} x path {strict := true} tail = .ok (.body ((plan tail).statement falseCode false)) := by
  have eq : r = withBrowser r r.browser := rfl
  rw [eq]
  generalize r.browser = flag
  cases flag <;> cases tail <;> rfl

private def covered (tree : Node) :=
  tree.contains .SwitchStatement && tree.fold fun x children =>
    match x with
    | .production .Statement _ _ [.production .BreakableStatement _ _ [.production .SwitchStatement ..]] =>
      Flow.Switch.test (fun _ => false) false x && children.all id
    | _ => children.all id

private def read (s : String) :=
  SourceTest.checkTree .script covered {}
    (s.toList.map fun ch => ⟨ch.val.toNat,by have := ch.valid; omega⟩)

#guard read "switch(x){case 0:if(y)break;else f();}" == some true
#guard read "function f(){while(x)switch(y){case 0:continue;default:return g();}}" == some true
#guard read "switch(x){case 0:let y;default:switch(y){case 1:break;}case 2:var z;}" == some true
#guard read "switch(x){default:continue;}" == none
#guard read "function f(){switch(x){case 0:let y;default:let y;}}" == none
#guard read "switch(x){case 0:using r=f();}" == none

end Checks.FunctionSwitch
