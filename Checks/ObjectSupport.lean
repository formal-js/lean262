import Ecma262.Runtime.ExpressionCoverage.Objects
import Checks.AtomSupport
import Checks.MethodDefinitionAudit

namespace Checks.ObjectSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Checks.ClassSyntax (MatchNT left right lp rp)
open Checks.MethodDefinitionAudit (ident computed params emptyBody)
open Checks.PatternAudit (thisT thisRhs rhs lb rb)
open Checks.AtomSupport (input_of_parse context valid)

set_option maxRecDepth 16384
set_option maxHeartbeats 550000

def dots : Token := {text := [46,46,46]}
def colon : Token := {text := [58]}

def shorthand : MatchNT .PropertyDefinition [ident] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [ident]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [ident] leaving rest
  refine Derivation.call (part := [ident]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .token (Checks.ASI.SourceCheck.letter 120 rfl .done) .done

def spread : MatchNT .PropertyDefinition [dots,thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [dots,thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl next
  exact .word rfl (thisRhs .done)

def pair : MatchNT .PropertyDefinition [lb,thisT,rb,colon,thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [lb,thisT,rb,colon,thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  refine Derivation.call (part := [lb,thisT,rb]) (ts := colon::thisT::rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.word rfl (thisRhs .done))
  prefixRule [lb,thisT,rb] leaving (colon::thisT::rest)
  exact .word rfl (thisRhs (rest := rb::colon::thisT::rest) (.word rfl .done))

def method : MatchNT .PropertyDefinition [lb,thisT,rb,lp,rp,left,right] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [lb,thisT,rb,lp,rp,left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl next
  prefixRule [lb,thisT,rb,lp,rp,left,right] leaving rest
  exact computed (rest := lp::rp::left::right::rest) (.word rfl
    (params (.word rfl (.word rfl (emptyBody (.word rfl .done))))))

def shorthandTree : Parse {} .ObjectLiteral [] [left,ident,Checks.ParameterErrors.comma,right] := by
  refine Derivation.call (part := [left,ident,Checks.ParameterErrors.comma,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .word (t := left) rfl ?_
  refine Derivation.call (part := [ident]) (ts := [Checks.ParameterErrors.comma,right])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.take (.word rfl (.word rfl .done)))
  exact shorthand .done

def pairTree : Parse {} .ObjectLiteral [] [left,lb,thisT,rb,colon,thisT,Checks.ParameterErrors.comma,right] := by
  refine Derivation.call (part := [left,lb,thisT,rb,colon,thisT,Checks.ParameterErrors.comma,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .word (t := left) rfl ?_
  refine Derivation.call (part := [lb,thisT,rb,colon,thisT]) (ts := [Checks.ParameterErrors.comma,right])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.take (.word rfl (.word rfl .done)))
  exact pair .done

def spreadTree : Parse {} .ObjectLiteral [] [left,dots,thisT,Checks.ParameterErrors.comma,right] := by
  refine Derivation.call (part := [left,dots,thisT,Checks.ParameterErrors.comma,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .word (t := left) rfl ?_
  refine Derivation.call (part := [dots,thisT]) (ts := [Checks.ParameterErrors.comma,right])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.take (.word rfl (.word rfl .done)))
  exact spread .done

def methodTree : Parse {} .ObjectLiteral [] [left,lb,thisT,rb,lp,rp,left,right,Checks.ParameterErrors.comma,right] := by
  refine Derivation.call (part := [left,lb,thisT,rb,lp,rp,left,right,Checks.ParameterErrors.comma,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .word (t := left) rfl ?_
  refine Derivation.call (part := [lb,thisT,rb,lp,rp,left,right]) (ts := [Checks.ParameterErrors.comma,right])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.take (.word rfl (.word rfl .done)))
  exact method .done

theorem simple (r : Realm) :
    Input (context r true) .ObjectLiteral (root shorthandTree) ∧
    Typed (context r true) (root shorthandTree) := by
  have p : Input (context r true) .ObjectLiteral (root shorthandTree) :=
    input_of_parse (ctx := context r true) shorthandTree [] (valid rfl rfl)
  exact ⟨p,Objects.shorthand_only p rfl rfl⟩


open LoopAudit (compile)
open LiteralObjects (computedName)

def nodeAt (n : Node) (i : Nat) := n.children[i]?.getD (.terminal [])

def code (path : List Nat) : OrdinaryFunctionSyntax :=
  let m := nodeAt (nodeAt (nodeAt (root methodTree) 1) 0) 0
  ⟨sourceText m.span,nodeAt m 2,nodeAt m 5,false,false,0::0::1::path,{}⟩

theorem compilation (r : Realm) (path : List Nat) (tail : Bool) :
    compile r {} (root spreadTree) path {} tail =
      ObjectLiteralAudit.result [.spread rhs.code] ∧
    compile r {} (root pairTree) path {} tail =
      ObjectLiteralAudit.result [.pair (.computed rhs.code) rhs.code] ∧
    compile r {} (root methodTree) path {} tail =
      ObjectLiteralAudit.result [.method (code path) (.computed rhs.code) .ordinary] := by
  cases tail <;> exact ⟨rfl,rfl,rfl⟩

end Checks.ObjectSupport
