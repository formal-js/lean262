import Ecma262.Runtime.StatementAudit.Hoistable.Parameters.Labelled
import Checks.HoistableReturns

namespace Checks.HoistableParameters
open Ecma262 Ecma262.Runtime Ecma262.Grammar StatementAudit ScriptSyntax SourceCode
open Checks.ParameterErrors (x dots comma left right MatchNT)
open Checks.ClassSyntax (binding bindingC eqToken className semi)
open Checks.PatternAudit (thisT thisRhs)
open Checks.Generators (fn lp rp lb rb)
open Checks.HoistableReturns (ret)
open Checks.WhileAudit (colon labelC)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def patternTokens := [dots,left,right]
def parameters := [x,eqToken,thisT,comma] ++ patternTokens
def arrow : Token := ⟨[61,62],false,[]⟩
def returned := [ret,binding,arrow,thisT,semi]
def tailTokens := [rp,lb] ++ returned ++ [rb]
def tokens := [fn,binding,lp] ++ parameters ++ tailTokens

def restPattern : MatchNT .FunctionRestParameter patternTokens := by
  intro env args rest out body next
  refine Derivation.call (part := patternTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := patternTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := dots) rfl ?_) rfl .done
  iterate 2 prefixRule [left,right] leaving rest
  exact .word rfl (.word rfl .done)

def formals : MatchNT .FormalParameters parameters := by
  intro env args rest out body next
  refine Derivation.call (part := parameters) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl next
  exact Checks.ParameterAudit.firstDefault (rest := comma::(patternTokens ++ rest))
    (.word rfl (restPattern (rest := rest) .done))

def arrowValue : MatchNT .Expression [binding,arrow,thisT] := by
  intro env args rest out body next
  refine Derivation.call (part := [binding,arrow,thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [binding,arrow,thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  prefixRule [binding,arrow,thisT] leaving rest
  refine Derivation.call (part := [binding]) (ts := arrow::thisT::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (bindingC (rest := arrow::thisT::rest) .done) rfl (.noLT rfl (.word rfl ?_))
  prefixRule [thisT] leaving rest
  refine .look rfl ?_
  prefixRule [thisT] leaving rest
  exact thisRhs (rest := rest) .done

def code : MatchNT .FunctionBody returned := by
  intro env args rest out body next
  refine Derivation.call (part := returned) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule returned leaving rest
  refine .take ?_
  iterate 2 prefixRule returned leaving rest
  refine Derivation.call (part := returned) (ts := rest)
    (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) ?_ ?_ rfl .done
  · intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl
  refine Derivation.call (part := returned) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact .word (t := ret) rfl (.noLT rfl (arrowValue (rest := semi::rest) (.word rfl .done)))

/-- function C(x=this,...{}){return C=>this;} -/
def declaration : MatchNT .FunctionDeclaration tokens := by
  intro env args rest out body next
  refine Derivation.call (part := tokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine .word (t := fn) rfl (bindingC (rest := lp::(parameters ++ tailTokens ++ rest))
    (.word (t := lp) rfl ?_))
  exact formals (rest := tailTokens ++ rest)
    (.word rfl (.word rfl (code (rest := rb::rest) (.word rfl .done))))

def parsed : Parse {} .FunctionDeclaration [] tokens := declaration (rest := []) .done

def labelled : Parse {} .LabelledStatement [] (binding :: colon :: tokens) := by
  firstRule (binding :: colon :: tokens)
  refine labelC (rest := colon::tokens) (.word rfl ?_)
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact declaration (rest := []) .done

theorem checks :
    Hoistable.Parameters.simpleTree (root parsed) = true ∧
    Hoistable.Returns.simpleTree (root parsed) = false ∧
    Hoistable.Parameters.simpleLabel (root labelled) = true ∧
    ExpressionCoverage.core (root parsed) = false ∧
    ExpressionCoverage.Script.covers (root parsed) = true ∧
    boundNames (root parsed) = .ok [className] ∧
    checkFunction {} (root parsed) = .ok () := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem cases_before (a g value : Bool) :
    Hoistable.Parameters.simpleTree (root (HoistableReturns.parse a g value)) = true ∧
    Hoistable.Parameters.simpleTree (root Checks.FunctionDefinitionAudit.ordinary) = true ∧
    Hoistable.Parameters.simpleTree (root Checks.HoistableCore.pattern) = true ∧
    Hoistable.Parameters.simpleTree (root Checks.GeneratorSyntax.syncDeclaration) = true := by
  have yielding : Hoistable.Parameters.simpleTree (root Checks.GeneratorSyntax.syncDeclaration) = true := by decide +kernel
  cases a <;> cases g <;> cases value <;> exact ⟨rfl,rfl,rfl,yielding⟩

theorem compiled (r : Realm) :
    (ScriptSyntax.translateBody r {} {} (root parsed)).isOk = true := by rfl

/-- The strict-mode uniqueness requirement covers every parameter
alternative. In the pinned 15.1.1, the additional non-strict duplicate
check applies only to the alternative without a rest binding or trailing comma. -/
def duplicateTokens := [x,comma,x,comma] ++ patternTokens
def duplicateSource := [fn,binding,lp] ++ duplicateTokens ++ tailTokens

def duplicate : Parse {} .FunctionDeclaration [] duplicateSource := by
  firstRule duplicateSource
  refine .word (t := fn) rfl (bindingC (rest := lp::(duplicateTokens ++ tailTokens))
    (.word (t := lp) rfl ?_))
  refine Derivation.call (part := duplicateTokens) (ts := tailTokens) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl
    (.word rfl (.word rfl (code (rest := [rb]) (.word rfl .done))))
  exact Checks.ParameterErrors.duplicate (rest := comma::(patternTokens ++ tailTokens))
    (.word rfl (restPattern (rest := tailTokens) .done))

theorem strict_rejection :
    Hoistable.Parameters.simpleTree (root duplicate) = true ∧
    checkFunction {} (root duplicate) = .ok () ∧
    checkFunction {strict := true} (root duplicate) = .error .syntaxError := ⟨rfl,rfl,rfl⟩

variable {r : Realm} {opts : Options} {n y : Node} {s : Site}

theorem direct (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .FunctionDeclaration) (supply : ExpressionCoverage.Script.Supply r opts n)
    (actual : s.tree = root parsed) : Local r opts (config r (base r) n) y s :=
  Hoistable.Parameters.local_ready ok req (by decide) supply (by rw [actual]; rfl)

theorem annex (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement) (pass : ExpressionCoverage.Script.covers n = true)
    (actual : s.tree = root labelled) : Local r opts (config r (base r) n) y s :=
  Hoistable.Parameters.labelled_ready ok req rfl (ExpressionCoverage.Script.supply ok pass)
    (by rw [actual];rfl)

end Checks.HoistableParameters
