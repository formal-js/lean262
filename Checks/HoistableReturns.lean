import Ecma262.Runtime.StatementAudit.Hoistable.LabelledReturns
import Checks.HoistableCore
import Checks.PatternAudit

namespace Checks.HoistableReturns
open Ecma262 Ecma262.Grammar Ecma262.Runtime StatementAudit ScriptSyntax SourceCode
open Hoistable.Returns
open Checks.Generators (asyncTok fn star lp rp lb rb)
open Checks.ClassSyntax (binding bindingC className semi)
open Checks.PatternAudit (spacedThis)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def ret : Token := {text := [114,101,116,117,114,110]}

def statements (value : Bool) := if value then [ret,spacedThis,semi] else [ret,semi]

def code (value : Bool) (ρ : Env) (args : List Argument) :
    Derivation {} (productions {}) ρ [.call .FunctionStatementList args]
      (statements value ++ [rb]) [rb] := by
  prefixRule (statements value) leaving [rb]
  refine .take ?_
  iterate 2 prefixRule (statements value) leaving [rb]
  refine Derivation.call (part := statements value) (ts := [rb])
    (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) ?_ ?_ rfl .done
  · intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl
  cases value
  · prefixRule [ret,semi] leaving [rb]
    exact .word rfl (.word rfl .done)
  refine Derivation.call (part := [ret,spacedThis,semi]) (ts := [rb])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .word (t := ret) rfl (.noLT rfl ?_)
  refine Derivation.call (part := [spacedThis]) (ts := [semi,rb])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 20 prefixRule [spacedThis] leaving [semi,rb]
  exact .word (t := spacedThis) rfl .done

def tokens (a g value : Bool) : Grammar.Stream :=
  (if a then [asyncTok] else []) ++ [fn] ++ (if g then [star] else []) ++
    [binding,lp,rp,lb] ++ statements value ++ [rb]

/-- All four named declaration forms, with and without a return value. -/
def parse (a g value : Bool) : Parse {} (Hoistable.goal a g) [] (tokens a g value) := by
  unfold Parse
  rw [← List.append_nil (tokens a g value)]
  cases a <;> cases g
  case' false.false =>
    firstRule (tokens false false value)
    refine .word (t := fn) rfl ?_
  case' false.true =>
    firstRule (tokens false true value)
    refine .word (t := fn) rfl (.word (t := star) rfl ?_)
  case' true.false =>
    firstRule (tokens true false value)
    refine .word (t := asyncTok) rfl (.noLT rfl (.word (t := fn) rfl ?_))
  case' true.true =>
    firstRule (tokens true true value)
    refine .word (t := asyncTok) rfl (.noLT rfl (.word (t := fn) rfl (.word (t := star) rfl ?_)))
  all_goals
    change Derivation _ _ _ _ ((_ ++ [rb]) ++ []) _
    rw [List.append_nil]
    refine bindingC (rest := [lp,rp,lb] ++ statements value ++ [rb]) (.word (t := lp) rfl ?_)
    refine Derivation.call (part := []) (ts := [rp,lb] ++ statements value ++ [rb])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
    refine Derivation.call (part := statements value) (ts := [rb])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
    first | exact code value _ _ | (prefixRule (statements value) leaving [rb]; exact code value _ _)

theorem named (a g value : Bool) :
    simpleTree (root (parse a g value)) = true ∧
    Hoistable.simpleTree (root (parse a g value)) = false ∧
    boundNames (root (parse a g value)) = .ok [className] ∧
    checkFunction {} (root (parse a g value)) = .ok () := by
  cases a <;> cases g <;> cases value <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem empty (a g : Bool) : simpleTree (root (HoistableSupport.parse a g)) = true :=
  includes_plain (HoistableSupport.resolved a g)

theorem boundaries :
    simpleTree (root Checks.GeneratorSyntax.syncDeclaration) = true ∧
    simpleTree (root Checks.FunctionDefinitionAudit.ordinary) = false ∧
    simpleTree (root Checks.HoistableCore.pattern) = false := ⟨by decide +kernel,rfl,rfl⟩

theorem direct (a g value : Bool) (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s (Hoistable.goal a g)) (actual : s.tree = root (parse a g value)) :
    Local r opts (config r (base r) n) y s :=
  local_core ok req (by cases a <;> cases g <;> decide) (by rw [actual]; exact (named a g value).1)

open Checks.WhileAudit (labelC colon)

def labelTokens := binding :: colon :: tokens false false true

def labelled : Parse {} .LabelledStatement [] labelTokens := by
  firstRule labelTokens
  refine labelC (rest := colon :: tokens false false true) (.word rfl ?_)
  refine Derivation.call (part := tokens false false true) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule (tokens false false true)
  refine .word (t := fn) rfl (bindingC (rest := [lp,rp,lb,ret,spacedThis,semi,rb]) (.word rfl ?_))
  refine Derivation.call (part := []) (ts := [rp,lb,ret,spacedThis,semi,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  exact Derivation.call (part := statements true) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (code true _ _) rfl (.word rfl .done)

theorem labels (two : Bool) :
    simpleLabel (root labelled) = true ∧ Labelled.simpleTree (root labelled) = false ∧
    simpleLabel (LabelledSupport.site two).tree = true ∧
    simpleLabel (root Checks.LabelAudit.decl) = false :=
  ⟨rfl,rfl,includes_labels (LabelledSupport.simple two),by decide +kernel⟩

theorem annex (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement) (actual : s.tree = root labelled) :
    Local r opts (config r (base r) n) y s :=
  labelled_core ok req rfl (by rw [actual]; rfl)

end Checks.HoistableReturns
