import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources.Execution
import Checks.ForLoopsCore
import Checks.StaticSeries

namespace Checks.StaticResources
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.ExpressionCoverage
open Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources
open Checks.StaticSeries (source address bodySite)
open Checks.ClassSyntax (MatchNT className atPath)
open Checks.ClassStaticBlocks (context make)
open Checks.BlocksCore (append)
open Checks.ForLoopsCore (resourceHead)
open Checks.BindingsCore (thisEntry)
open ReferenceRecords ArgumentAudit

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def usingList : MatchNT .StatementList resourceHead := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := resourceHead) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  refine Derivation.call (part := resourceHead) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := resourceHead) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  exact Checks.ForLoopsCore.resource (rest := rest) .done

def parsed := make (append usingList Checks.BodiesCore.thrown) (ρ := fun _ => false) (args := [])
  (rest := []) .done

def code := ScriptBody.list [DeclarationAudit.lexicalBody true .resource [thisEntry],
  StatementAudit.plain (.throw Checks.PatternAudit.rhs.code)]

theorem registration (r : Realm) (path : List Nat) :
    let x := root parsed
    simple x = true ∧ validClassStaticBlockBody (bodySite x) = true ∧
    lexicallyDeclaredNames (bodySite x) = .ok [className] ∧
    Objects.Gives (context r) path (bodySite x) (.body code) ∧
    code.usingDecl = true := by
  refine ⟨old_or_new,rfl,rfl,rfl,rfl⟩
  where
  old_or_new : simple (root parsed) = true := by
    apply Bool.or_eq_true_iff.mpr
    right
    apply FunctionLists.Nested.included_items
    apply FunctionLists.Flow.included_items
    apply FunctionLists.Family.extend_items FunctionLists.includes_basic
    apply FunctionLists.Conditions.contains_old
    change FunctionLists.items FunctionLists.direct (atPath (root parsed) [0,0,2]) = true
    refine Eq.trans (FunctionLists.items.eq_2 ..) (Bool.and_eq_true_iff.mpr ⟨?_,rfl⟩)
    exact Eq.trans (FunctionLists.items.eq_1 ..) rfl

/-- A nullish asynchronous marker triggers Await before the earlier
synchronous disposer even when the body threw. A second failure then
takes precedence over the previous throw via a SuppressedError. -/
theorem marker (δ : Dispatch) (r : Realm) (obj fn : ObjectId) (waitFor : AwaitOp) (err : Value) :
    let resource : DisposableResource := ⟨some obj,false,some fn,by simp⟩
    run δ (disposeResources r [resource,DeclarationAudit.marker] (.throw err) (some waitFor)) =
      (followed (run δ (waitFor .undefined)) fun _ =>
       inspect (dispatchCall δ (.object fn) (.object obj) []) fun
       | .ok _ => success (.throw err)
       | .error e => followed (run δ (thrownValue r e)) fun v =>
           followed (Disposal.replace δ r (.throw err) v) success) := by
  intro resource
  rw [Disposal.dispose]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    Disposal.walk,resource,DeclarationAudit.marker]
  congr 1

def check (s : String) : Option Bool := do
  let .yes t _ := SourceDecision.totalAccepted .script {} (source s) | none
  let some x := AnnexC.occurrence t address | none
  return simple x

#guard check "class C{static{using C=this;throw this;}}" == some true
#guard check "class C{static{using a=null,b=null;let v;}}" == some true
#guard check "class C{static{await using C=this;}}" == none
#guard check "class C{static{using C;}}" == none

end Checks.StaticResources
