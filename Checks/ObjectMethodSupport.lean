import Ecma262.Runtime.ExpressionCoverage.ObjectMethods
import Checks.MethodDefinitionAudit
import Checks.AtomSupport

namespace Checks.ObjectMethodSupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar ScriptSyntax
open ExpressionCoverage (Input Typed)
open ExpressionCoverage.ObjectMethods (plain)
open Checks.ClassSyntax (MatchNT left right lp rp atPath)
open Checks.MethodDefinitionAudit (ordinary generator asyncMethod asyncGen duplicateMethod
  publicKey getT setT ident emptyBody)
open Checks.ParameterErrors (paramX x emptyPattern)
open Checks.AtomSupport (valid context input_of_parse)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {xs : Grammar.Stream}
def getSpan := [getT,ident,lp,rp,left,right]
def setSpan (xs : Grammar.Stream) := [setT,ident,lp] ++ xs ++ [rp,left,right]

def getX : MatchNT .MethodDefinition getSpan := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := getSpan) (ts := rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) (.word rfl ?_) rfl more
  exact publicKey (rest := lp::rp::left::right::rest) (.word rfl
    (.word rfl (.word rfl (emptyBody (.word rfl .done)))))

def setX (item : MatchNT .FormalParameter xs) : MatchNT .MethodDefinition (setSpan xs) := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := setSpan xs) (ts := rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp) ?_ rfl more
  simp only [setSpan,List.append_assoc,List.cons_append,List.nil_append]
  refine .word rfl (publicKey (rest := lp :: (xs ++ (rp::left::right::rest))) (.word rfl ?_))
  exact Derivation.call (part := xs) (ts := rp::left::right::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (item (rest := rp::left::right::rest) .done) rfl
    (.word rfl (.word rfl (emptyBody (.word rfl .done))))

def getter : Parse {} .MethodDefinition [] getSpan := getX (rest := []) .done
def setter : Parse {} .MethodDefinition [] (setSpan [x]) := setX paramX (rest := []) .done
def patterned : Parse {} .MethodDefinition [] (setSpan [left,right]) := setX emptyPattern (rest := []) .done

theorem six :
    [root ordinary,root getter,root setter,root generator,root asyncMethod,root asyncGen].all plain = true :=
  by rfl

theorem boundary :
    plain (root patterned) = false ∧ plain (root duplicateMethod) = true ∧
    SourceCode.checkFunction {} (root duplicateMethod) = .error .syntaxError := ⟨rfl,rfl,rfl⟩

def property (m : MatchNT .MethodDefinition xs) : MatchNT .PropertyDefinition xs := by
  intro ρ args rest out suffix more
  exact Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) (m (rest := rest) .done) rfl more

def separator := Checks.ParameterErrors.comma
def listSpan := getSpan ++ [separator] ++ setSpan [x]
def objSpan := left :: (listSpan ++ [separator,right])

/-- A getter and setter with the same public name, followed by a trailing comma. -/
def pair : Parse {} .ObjectLiteral [] objSpan := by
  refine Derivation.call (part := objSpan) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl ?_) rfl .done
  refine Derivation.call (part := listSpan) (ts := [separator,right]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.take (.word rfl (.word rfl .done)))
  refine Derivation.call (part := getSpan) (ts := separator :: (setSpan [x] ++ [separator,right]))
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl
    (.word rfl (property (setX paramX) (rest := [separator,right]) .done))
  exact property getX (rest := separator :: (setSpan [x] ++ [separator,right])) .done

def restored := Grammar.ASI.restoreSpans [] (root pair)

def getSyntax (strict : Bool) (path : List Nat) : OrdinaryFunctionSyntax :=
  ⟨sourceText getSpan,emptyMethodParams,atPath restored [5,0,0,0,1],strict,false,0::0::0::1::path,{}⟩

def setSyntax (strict : Bool) (path : List Nat) : OrdinaryFunctionSyntax :=
  ⟨sourceText (setSpan [x]),atPath restored [3,0,2,1],atPath restored [6,0,2,1],
    strict,false,0::2::1::path,{}⟩

theorem compile_members (r : Realm) (strict : Bool) (path : List Nat) :
    LoopAudit.compile r {} (atPath restored [0,0,0,1]) (0::0::0::1::path) {strict} false =
      .ok (.member (.method (getSyntax strict path) Checks.MethodDefinitionAudit.property .getter)) ∧
    LoopAudit.compile r {} (atPath restored [0,2,1]) (0::2::1::path) {strict} false =
      .ok (.member (.method (setSyntax strict path) Checks.MethodDefinitionAudit.property .setter)) := by
  cases strict <;> constructor <;> rfl

theorem accessors (r : Realm) (strict : Bool) :
    Input (context r strict) .ObjectLiteral restored ∧ Typed (context r strict) restored := by
  refine ⟨input_of_parse (ctx := context r strict) pair [] (valid rfl (by cases strict <;> rfl)),?_⟩
  intro path tail
  cases strict <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

end Checks.ObjectMethodSupport
