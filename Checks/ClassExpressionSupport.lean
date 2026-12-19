import Ecma262.Runtime.ExpressionCoverage.Core
import Ecma262.Runtime.SourceDecision
import Checks.AtomSupport
import Checks.ClassSupport

namespace Checks.ClassExpressionSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Checks.AtomSupport (input_of_parse context valid)
open Checks.ClassSyntax (keyword binding bindingC left right className singleton appendElement
    expression namedExpression privateField staticBlock atPath fieldElement)
open Checks.ClassSupport (emptyElement)
open LoopAudit

set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

def bare : Parse {} .ClassExpression [] [keyword,left,right] := by
  refine Derivation.call (part := [keyword,left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.skip ?_)) rfl .done
  exact Derivation.call (part := [left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip (.word rfl (.skip (.word rfl .done)))) rfl .done

def named : Parse {} .ClassExpression [] [keyword,binding,left,right] := by
  refine Derivation.call (part := [keyword,binding,left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl .done
  refine bindingC (rest := [left,right]) ?_
  exact Derivation.call (part := [left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip (.word rfl (.skip (.word rfl .done)))) rfl .done

def semis := namedExpression (appendElement (singleton emptyElement) emptyElement)
def mixed := expression (appendElement (singleton privateField) staticBlock)

theorem empty (r : Realm) (strict : Bool) :
    Typed (context r strict) (ASI.restoreSpans [] (root bare)) ∧
    Typed (context r strict) (ASI.restoreSpans [] (root named)) ∧
    ExpressionCoverage.Classes.binding (root bare) = none ∧
    ExpressionCoverage.Classes.binding (root named) = some className := by
  have anon := input_of_parse (ctx := context r strict) bare [] (valid rfl (by cases strict <;> rfl))
  have known := input_of_parse (ctx := context r strict) named [] (valid rfl (by cases strict <;> rfl))
  exact ⟨ExpressionCoverage.Classes.empty anon rfl rfl,ExpressionCoverage.Classes.plain known rfl rfl,
    rfl,rfl⟩

theorem semicolons (r : Realm) (strict : Bool) :
    Typed (context r strict) (ASI.restoreSpans [] (root semis)) ∧
    (classElements (root semis)).length = 2 ∧ constructorMethod (root semis) = none ∧
    nonConstructorElements (root semis) = [] := by
  have p := input_of_parse (ctx := context r strict) semis [] (valid rfl (by cases strict <;> rfl))
  exact ⟨ExpressionCoverage.Classes.leaf p rfl rfl rfl rfl,rfl,rfl,rfl⟩

/-- Both class forms occur in strict mode even under a non-strict parent.
Only the anonymous expression has a named-evaluation hook. -/
theorem inference (r : Realm) (path : List Nat) (tail : Bool) :
    let a := ClassAudit.syntaxTree r {} (root bare) none []
    let flags : SourceFlags := .ofConfig {strict := true}
    let ca := classExpression (sourceText (root bare).span) none [] flags none
    let cb := classExpression (sourceText (root named).span) none [] flags (some className)
    compile r {} (root bare) path {} tail = .ok (.expr ca) ∧
    compile r {} (root named) path {} tail = .ok (.expr cb) ∧
    ca.named r = some (fun key => classExpressionEvaluation a none (some key)) ∧
    cb.named r = none ∧
    StrictMode.atPath false (root named) [1] = some true := by
  exact ⟨by cases tail <;> rfl,by cases tail <;> rfl,classExpression_named ..,
    classExpression_named ..,rfl⟩

def first := [0,0,0,1,1]
def second := [1,0,1,1]

theorem populated (r : Realm) (path : List Nat) (tail : Bool) :
    let n := root mixed
    let field := fieldElement (atPath n first) (first ++ path)
    let block := IR.ClassElement.mk (atPath n second)
      (.block (atPath n (2::0::second)) (0::second ++ path))
    let compiled := ClassAudit.syntaxTree r {} n none [field,block]
    compile r {} n path {} tail = .ok (.expr (classExpression (sourceText n.span) none [field,block]
        (.ofConfig {strict := true}) none)) ∧
      ClassAudit.Corresponds compiled n := by
  exact ⟨by cases tail <;> rfl,⟨rfl,rfl,rfl,rfl⟩⟩

def ext : Token := {text := [101,120,116,101,110,100,115],leading := [32]}
def inner : Token := {keyword with leading := [32]}
def baseTokens := [inner,binding,left,right]
def nestedTokens := keyword :: ext :: baseTokens ++ [left,right]

/-- A ClassExpression used directly as the LeftHandSideExpression of
another class, in the original generated grammar. -/
def nested : Parse {} .ClassExpression [] nestedTokens := by
  refine Derivation.call (part := nestedTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.skip ?_)) rfl .done
  refine Derivation.call (part := ext :: baseTokens ++ [left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := ext :: baseTokens) (ts := [left,right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl (.word rfl (.skip (.word rfl .done)))
  iterate 3
    refine Derivation.call (part := baseTokens) (ts := [left,right]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := baseTokens) (ts := [left,right])
    (r := ⟨[],[.call .ClassExpression [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine Derivation.call (part := baseTokens) (ts := [left,right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl .done
  refine bindingC (rest := [left,right,left,right]) ?_
  exact Derivation.call (part := [left,right]) (ts := [left,right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip (.word rfl (.skip (.word rfl .done)))) rfl .done

theorem nested_strict (r : Realm) :
    let x := ASI.restoreSpans [] (root nested)
    Typed (context r false) x ∧ StrictMode.atPath false x [1,0,1,0,0,0,0,1] = some true := by
  have p := input_of_parse (ctx := context r false) nested [] (valid rfl rfl)
  exact ⟨core_typed (root := ASI.restoreSpans [] (root nested)) rfl (.self _) (by decide) (by decide) p,rfl⟩

def accepted (s : String) : Bool :=
  let src : Grammar.Source := s.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩
  match SourceDecision.totalAccepted .script {} src with
  | .yes _ _ => true
  | .no _ => false

#guard accepted "(class {});"
#guard accepted "let C = class D {;;};"
#guard accepted "(class extends (class {}) {});"
#guard !accepted "(class eval {});"
#guard !accepted "(class C { #x; #x; });"

end Checks.ClassExpressionSupport
