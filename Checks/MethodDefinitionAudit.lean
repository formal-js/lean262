import Ecma262.Runtime.MethodDefinitionAudit
import Checks.ParameterErrors
import Checks.PatternAudit

namespace Checks.MethodDefinitionAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.MethodDefinitionAudit
open Checks.ClassSyntax (MatchNT left right lp rp privateX xName atPath)
open Checks.PatternAudit (lb rb thisT thisRhs rhs)
open Checks.ParameterErrors (paramX x duplicate comma)
open ScriptSyntax

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def getT : Token := {text := [103,101,116]}
def setT : Token := {text := [115,101,116]}
def asyncT : Token := {text := [97,115,121,110,99]}
def star : Token := {text := [42]}
def ident : Token := {text := [120],leading := [32]}

def privateKey : MatchNT .ClassElementName [privateX] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [privateX]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.token ?_ .done) rfl next
  refine Derivation.call (part := input privateX.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [35]) (ts := input [120]) rfl ?_) rfl .done
  exact Checks.ASI.SourceCheck.letter 120 rfl .done

def computed : MatchNT .ClassElementName [lb,thisT,rb] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [lb,thisT,rb]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [lb,thisT,rb]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lb,thisT,rb]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := lb) rfl ?_) rfl .done
  exact thisRhs (rest := rb::rest) (.word rfl .done)

def publicKey : MatchNT .ClassElementName [ident] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [ident]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 2 prefixRule [ident] leaving rest
  exact .token (Checks.ASI.SourceCheck.letter 120 rfl .done) .done

def params : MatchNT .UniqueFormalParameters [] := by
  intro ρ args rest out body next
  refine Derivation.call (part := []) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [] leaving rest
  exact .done

def emptyBody : MatchNT .FunctionBody [] := by
  intro ρ args rest out body next
  refine Derivation.call (part := []) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [] leaving rest
  exact .skip .done

def ordinary : Parse {} .MethodDefinition [] [lb,thisT,rb,lp,rp,left,right] := by
  firstRule [lb,thisT,rb,lp,rp,left,right]
  exact computed (rest := [lp,rp,left,right]) (.word rfl
    (params (.word rfl (.word rfl (emptyBody (.word rfl .done))))))

def getter : Parse {} .MethodDefinition [] [getT,privateX,lp,rp,left,right] := by
  refine Derivation.call (part := [getT,privateX,lp,rp,left,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) (.word rfl ?_) rfl .done
  exact privateKey (rest := [lp,rp,left,right]) (.word rfl
    (.word rfl (.word rfl (emptyBody (.word rfl .done)))))

def setter : Parse {} .MethodDefinition [] [setT,privateX,lp,x,rp,left,right] := by
  refine Derivation.call (part := [setT,privateX,lp,x,rp,left,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp) (.word rfl ?_) rfl .done
  refine privateKey (rest := [lp,x,rp,left,right]) (.word rfl ?_)
  exact Derivation.call (part := [x]) (ts := [rp,left,right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (paramX .done) rfl
    (.word rfl (.word rfl (emptyBody (.word rfl .done))))

def generator : Parse {} .MethodDefinition [] [star,ident,lp,rp,left,right] := by
  refine Derivation.call (part := [star,ident,lp,rp,left,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule [star,ident,lp,rp,left,right] leaving []
  refine .word rfl (publicKey (rest := [lp,rp,left,right]) (.word rfl
    (params (.word rfl (.word rfl ?_)))))
  exact Derivation.call (part := []) (ts := [right]) (r := ⟨[],_,.always⟩) (.head _)
    (by simp) (emptyBody .done) rfl (.word rfl .done)

def asyncMethod : Parse {} .MethodDefinition [] [asyncT,ident,lp,rp,left,right] := by
  refine Derivation.call (part := [asyncT,ident,lp,rp,left,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  prefixRule [asyncT,ident,lp,rp,left,right] leaving []
  refine .word rfl (.noLT rfl (publicKey (rest := [lp,rp,left,right]) (.word rfl
    (params (.word rfl (.word rfl ?_))))))
  exact Derivation.call (part := []) (ts := [right]) (r := ⟨[],_,.always⟩) (.head _)
    (by simp) (emptyBody .done) rfl (.word rfl .done)

def asyncGen : Parse {} .MethodDefinition [] [asyncT,star,ident,lp,rp,left,right] := by
  refine Derivation.call (part := [asyncT,star,ident,lp,rp,left,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  prefixRule [asyncT,star,ident,lp,rp,left,right] leaving []
  refine .word rfl (.noLT rfl (.word rfl (publicKey (rest := [lp,rp,left,right]) (.word rfl
    (params (.word rfl (.word rfl ?_)))))))
  exact Derivation.call (part := []) (ts := [right]) (r := ⟨[],_,.always⟩) (.head _)
    (by simp) (emptyBody .done) rfl (.word rfl .done)

def duplicateMethod : Parse {} .MethodDefinition [] [ident,lp,x,comma,x,rp,left,right] := by
  firstRule [ident,lp,x,comma,x,rp,left,right]
  refine publicKey (rest := [lp,x,comma,x,rp,left,right]) (.word rfl ?_)
  refine Derivation.call (part := [x,comma,x]) (ts := [rp,left,right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl (.word rfl (emptyBody (.word rfl .done))))
  exact Derivation.call (part := [x,comma,x]) (ts := [rp,left,right]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (duplicate .done) rfl .done

def property : IR.MethodKey := .property (.text (lit "x"))

theorem computed_method (r : Realm) :
    let tree := root ordinary
    translateBody r {} {} tree = .ok (.member (.method
      ⟨sourceText tree.span,atPath (root ordinary) [2],atPath (root ordinary) [5],false,false,[],{}⟩
      (.property (.computed rhs.code)) .ordinary)) := by rfl

def getCode : OrdinaryFunctionSyntax :=
  ⟨sourceText (root getter).span,emptyMethodParams,atPath (root getter) [5],true,false,[],{}⟩
def setCode : OrdinaryFunctionSyntax :=
  ⟨sourceText (root setter).span,atPath (root setter) [3],atPath (root setter) [6],true,false,[],{}⟩

theorem accessors (r : Realm) :
    translateBody r {strict := true} {} (root getter) =
      .ok (.member (.method getCode (.privateIdentifier xName) .getter)) ∧
    translateBody r {strict := true} {} (root setter) =
      .ok (.member (.method setCode (.privateIdentifier xName) .setter)) ∧
    expectedArgumentCount getCode.params = 0 ∧ expectedArgumentCount setCode.params = 1 ∧
    Classes.validPrivateBindings ([
      classSite (root getter) none (root getter).span (fun _ => false),
      classSite (root setter) none (root setter).span (fun _ => false)
    ].filterMap Classes.privateBinding) = true := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem rejected_as_object :
    ExpressionErrors.checkPrimary false false false (.production .PropertyDefinition
      (root getter).span (fun _ => false) [root getter]) = .error .syntaxError ∧
    literalMethod (.method setCode (.privateIdentifier xName) .setter) = .error .syntaxError :=
  ⟨rfl,rfl⟩

def genCode : OrdinaryFunctionSyntax :=
  ⟨sourceText (root generator).span,atPath (root generator) [3,0],atPath (root generator) [6,0],
    false,false,[9],{}⟩
def asyncCode : OrdinaryFunctionSyntax :=
  ⟨sourceText (root asyncMethod).span,atPath (root asyncMethod) [3,0],atPath (root asyncMethod) [6,0],
    false,true,[9],{}⟩
def asyncGenCode : OrdinaryFunctionSyntax :=
  ⟨sourceText (root asyncGen).span,atPath (root asyncGen) [4,0],atPath (root asyncGen) [7,0],
    false,true,[9],{}⟩

theorem chain_productions (r : Realm) :
    translateBody r {} {} (root generator) [9] = .ok (.member (.generatorMethod genCode property)) ∧
    translateBody r {} {} (root asyncMethod) [9] = .ok (.member (.method asyncCode property .asynchronous)) ∧
    translateBody r {} {} (root asyncGen) [9] = .ok (.member (.generatorMethod asyncGenCode property)) :=
  ⟨rfl,rfl,rfl⟩

theorem repeated (r : Realm) (strict : Bool) :
    SourceCode.checkFunction {strict} (root duplicateMethod) = .error .syntaxError ∧
    translateBody r {strict} {} (root duplicateMethod) = .error .syntaxError := by
  cases strict <;> exact ⟨rfl,rfl⟩

theorem only_local (n : PrivateName) :
    selection n.description (some (.scope (.scope .root [n]) [])) = ReferenceRecords.unavailable ∧
    selection n.description (some (.scope .root [n])) = ReferenceRecords.success (.inr n) := by
  simp [selection]

end Checks.MethodDefinitionAudit
