import Ecma262.Runtime.StatementAudit.LabelledCore
import Checks.LabelledSupport

namespace Checks.LabelledCore
open Ecma262 Ecma262.Grammar Ecma262.Runtime Runtime.StatementAudit
open Checks.ClassSyntax (MatchNT binding semi left right className)
open Checks.WhileAudit (brk jump colon)
open Checks.LabelAudit (labelled block asStatement script)
def x : Token := {text := [120]}
open Checks.LabelledSupport (first)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

def inner {ts : Grammar.Stream} (last : MatchNT .Statement ts) :
    MatchNT .LabelledStatement (x :: colon :: ts) := by
  intro ρ args rest out body next
  refine Derivation.call (part := x :: colon :: ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [x]) (ts := colon :: (ts ++ rest)) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · refine Derivation.call (part := [x]) (ts := colon :: (ts ++ rest)) (r := ⟨[],_,.exclude ReservedWord⟩)
      (.head _) (by simp) (.token (t := x) ?_ .done) rfl .done
    exact Checks.ASI.SourceCheck.letter 120 rfl .done
  prefixRule ts leaving rest
  exact last .done

def empty : MatchNT .Statement [semi] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  prefixRule [semi] leaving rest
  exact .word rfl .done

def chain {ts : Grammar.Stream} (last : MatchNT .Statement ts) :
    Parse {} .LabelledStatement [] (binding :: colon :: x :: colon :: ts) := by
  rw [←List.append_nil (binding :: colon :: x :: colon :: ts)]
  exact labelled (asStatement (inner last)) (rest := []) .done

theorem covers :
    Labelled.covered (root (chain empty)) = true ∧
    Labelled.covered (root (chain (block (block empty)))) = true ∧
    Labelled.covered (root (chain jump)) = true ∧
    Labelled.covered (root (chain Checks.LabelAudit.cont)) = false ∧
    Labelled.covered (Checks.LabelledSupport.site true).tree = true := ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- C: x: break C; targets the outer label. Removing that label
leaves a valid grammar derivation with an early error. -/
theorem outerBreak :
    SourceCode.check .script {} (root (Checks.LabelAudit.target (asStatement (inner jump)))) = .ok () ∧
    SourceCode.check .script {} (root (script (asStatement (inner jump)))) = .error .syntaxError ∧
    SourceCode.check .script {} (root (Checks.LabelAudit.target (asStatement (labelled jump)))) =
      .error .syntaxError := ⟨rfl,rfl,rfl⟩

def scriptItem :=
  first (first (first (root (Checks.LabelAudit.target (asStatement (inner jump))))))
def outerSite : Site := ⟨root (chain jump),[0,0,0,0,0],false⟩

theorem compiled (r : Realm) : Local {r with browser := false} {} {} scriptItem outerSite :=
  ⟨_,rfl,⟨_,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem checked (ok : SourceCode.Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement)
    (clean : ExpressionCoverage.Script.Supply r opts n) (yes : Labelled.covered s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  Labelled.local_with ok req rfl clean yes


/-- Blocks preserve active labels. They do not grant iteration targets. -/
theorem nested :
    Labelled.covered (root (chain (block (block jump)))) = true ∧
    Labelled.covered (root (chain (block Checks.LabelAudit.cont))) = false ∧
    SourceCode.check .script {} (root (Checks.LabelAudit.target
      (asStatement (inner (block (block jump)))))) = .ok () ∧
    SourceCode.check .script {} (root (script (asStatement (inner (block jump))))) =
      .error .syntaxError := ⟨rfl,rfl,rfl,rfl⟩

def nestedItem :=
  first (first (first (root (Checks.LabelAudit.target (asStatement (inner (block (block jump))))))))
def nestedSite : Site := ⟨root (chain (block (block jump))),[0,0,0,0,0],false⟩

theorem compiledNested (r : Realm) :
    Local {r with browser := false} {} {} nestedItem nestedSite :=
  ⟨_,rfl,⟨_,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

end Checks.LabelledCore
