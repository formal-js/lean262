import Ecma262.Runtime.StatementAudit.ExceptionsCore
import Checks.BlocksCore
import Checks.TrySupport

namespace Checks.ExceptionsCore
open Ecma262 Ecma262.Runtime Ecma262.Grammar StatementAudit Exceptions SourceCode ScriptSyntax
open Checks.ClassSyntax (MatchNT left right binding semi className)
open Checks.ASI (lp rp falsity)
open Checks.TryAudit (tryTok catchTok finallyTok blank allParts)
open Checks.BodiesCore (expression thrown pause exit debuggerT)
open Checks.BlocksCore (single nest append wrap)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {xs ys zs : Grammar.Stream}

def armBlock (list : MatchNT .StatementList xs) : MatchNT .Block (wrap xs) := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := wrap xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  simp only [wrap,List.cons_append,List.append_assoc]
  exact .word rfl (.take (list (rest := right :: rest) (.word rfl .done)))

def handler (param : MatchNT .CatchParameter xs) (body : MatchNT .Block ys) :
    MatchNT .Catch (catchTok :: lp :: (xs ++ rp :: ys)) := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := catchTok :: lp :: (xs ++ rp :: ys)) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl more
  simp only [List.cons_append,List.append_assoc]
  exact .word rfl (.word rfl (param (rest := rp :: (ys ++ rest))
    (.word rfl (body (rest := rest) .done))))

def optionalCatch (body : MatchNT .Block ys) : MatchNT .Catch (catchTok :: ys) := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := catchTok :: ys) (ts := rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl more
  exact .word rfl (body (rest := rest) .done)

def cleanup (body : MatchNT .Block ys) : MatchNT .Finally (finallyTok :: ys) := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := finallyTok :: ys) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl more
  exact .word rfl (body (rest := rest) .done)

def sequence (body : MatchNT .Block xs) (caught : MatchNT .Catch ys) (finish : MatchNT .Finally zs) :
    Parse {} .TryStatement [] (tryTok :: (xs ++ (ys ++ zs))) := by
  rw [← List.append_nil (tryTok :: (xs ++ (ys ++ zs)))]
  refine Derivation.call (part := tryTok :: (xs ++ (ys ++ zs))) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  simp only [List.cons_append,List.append_assoc]
  exact .word rfl (body (rest := ys ++ (zs ++ [])) (caught (rest := zs ++ []) (finish (rest := []) .done)))

def nested := sequence (armBlock (single (nest (append (single expression) thrown))))
  (handler Checks.TrySupport.simple (armBlock (single pause))) (cleanup (armBlock (single expression)))
def unbound := sequence (armBlock (single thrown)) (optionalCatch (armBlock (single pause))) (cleanup blank)
def pattern := sequence blank (handler Checks.TrySupport.singlePattern blank) (cleanup blank)
def jump := sequence blank (optionalCatch (armBlock (single exit))) (cleanup blank)

theorem shapes :
    simpleTree (root allParts) = true ∧ simpleTree (root nested) = true ∧
    simpleTree (root unbound) = true ∧ simpleTree (root pattern) = true ∧
    simpleTree (root jump) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The structural filter intentionally accepts both catch forms even
when a same-name var is present. The legacy exception applies only to
an identifier catch and only when selected by the script options. -/
theorem catch_scope :
    let t := root (Checks.TrySupport.conflict Checks.TrySupport.simple)
    let u := root (Checks.TrySupport.conflict Checks.TrySupport.singlePattern)
    simpleTree t = true ∧ simpleTree u = true ∧
    validStatements {} false false t = .error .syntaxError ∧
    validStatements {} false true t = .ok () ∧
    validStatements {} false true u = .error .syntaxError :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem supported {r : Realm} {opts : Options} {n y : Node} {s : Site}
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .TryStatement)
    (clean : ExpressionCoverage.Script.Supply r opts n)
    (leaf : s.tree = root nested) :
    Local r opts (config r (base r) n) y s ∧
    Installed r opts (config r (base r) n) s.tree s.path :=
  ⟨local_with ok req rfl clean (by rw [leaf]; exact shapes.2.1),
    install_with ok req rfl clean (by rw [leaf]; exact shapes.2.1)⟩

theorem supported_pattern {r : Realm} {opts : Options} {n y : Node} {s : Site}
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .TryStatement)
    (covered : ExpressionCoverage.Script.covers n = true)
    (leaf : s.tree = root pattern) :
    Installed r opts (config r (base r) n) s.tree s.path :=
  install_with ok req rfl (ExpressionCoverage.Script.supply ok covered)
    (by rw [leaf]; exact shapes.2.2.2.1)

/-- The generated tree for a nested throw, an identifier catch and a
finalizer compiles to exactly the three indicated programs. This also
identifies their run relation for every dispatch and both browser modes. -/
theorem programs (r : Realm) (path : List Nat) :
    let web := Blocks.legacy r {}
    let debug := plain .debugger
    let expr := plain (.expression (.literal (.boolean false)))
    let abrupt := plain (.throw Checks.PatternAudit.rhs.code)
    let body := Blocks.result web [Blocks.result web [expr,abrupt]]
    let arms := TryAudit.Arms.both (Blocks.result web [debug])
      (some (.binding className)) (Blocks.result web [expr])
    Runtime.LoopAudit.compile r {} (root nested) path {} false =
      .ok (.body (arms.program body)) ∧
    ∀ δ, ReferenceRecords.run δ ((arms.program body).run r) = arms.effect δ r body := by
  intro web debug expr abrupt body arms
  constructor
  · unfold arms body web debug expr abrupt
    have eq : r = Checks.BlocksCore.setBrowser r r.browser := rfl
    rw [eq]
    generalize r.browser = b
    cases b <;> rfl
  · intro δ
    exact TryAudit.run_program (by simp [arms,TryAudit.Arms.valid,TryAudit.paramDistinct,
      IR.CatchParam.names])

end Checks.ExceptionsCore
