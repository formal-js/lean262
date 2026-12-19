import Ecma262.Runtime.TryAudit
import Checks.PatternAudit

namespace Checks.TryAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Ecma262.Runtime.TryAudit
open Checks.ClassSyntax (MatchNT binding bindingC semi className left right)
open Checks.ASI (lp rp)
open Checks.PatternAudit (spacedThis rhs)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def throwTok : Token := {text := [116,104,114,111,119]}
def tryTok : Token := {text := [116,114,121]}
def catchTok : Token := {text := [99,97,116,99,104]}
def finallyTok : Token := {text := [102,105,110,97,108,108,121]}

def throwThis : Parse {} .ThrowStatement [] [throwTok,spacedThis,semi] := by
  firstRule [throwTok,spacedThis,semi]
  refine .word rfl (.noLT rfl ?_)
  refine Derivation.call (part := [spacedThis]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 20 prefixRule [spacedThis] leaving [semi]
  exact .word (t := spacedThis) rfl .done

theorem no_linebreak (broken : next.lineBefore = true) :
    ¬ Nonempty (Parse cfg .ThrowStatement args (kw :: next :: rest)) := by
  rintro ⟨d⟩
  have line := (throw_shape d).1
  simp [sameLine,broken] at line

def blank : MatchNT .Block [left,right] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.skip (.word rfl .done))) rfl next

def catcher : MatchNT .Catch [catchTok,lp,binding,rp,left,right] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [catchTok,lp,binding,rp,left,right]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word rfl (.word rfl ?_)) rfl next
  refine Derivation.call (part := [binding]) (ts := rp :: left :: right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl (blank (rest := rest) .done))
  exact bindingC (rest := rp :: left :: right :: rest) .done

def allParts : Parse {} .TryStatement []
    [tryTok,left,right,catchTok,lp,binding,rp,left,right,finallyTok,left,right] := by
  refine Derivation.call
    (part := [tryTok,left,right,catchTok,lp,binding,rp,left,right,finallyTok,left,right])
    (ts := []) (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp)
    (.word rfl (blank (rest := [catchTok,lp,binding,rp,left,right,finallyTok,left,right])
      (catcher (rest := [finallyTok,left,right]) ?_))) rfl .done
  refine Derivation.call (part := [finallyTok,left,right]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word rfl (blank (rest := []) .done)) rfl .done

variable {δ : Dispatch} {h final : Heap} {r : Realm} {out : Outcome Completion}

theorem translated_throw :
    ScriptSyntax.translateBody r {} {} (root throwThis) =
      .ok (.body {code := .throw rhs.code}) := by rfl

def bothRun (r : Realm) : Statement :=
  tryStatement {r with browser := false} emptyStatement
    (some (catchClause (some (identifier className)) emptyStatement)) (some emptyStatement)

/-- The lowered statement, whose denotation is `bothRun`. -/
def bothCode : IR.Stmt :=
  .try (.block [] [] false) (some ⟨some (.binding className),.block [] [] false⟩)
    (some (.block [] [] false))

theorem both_denote : bothCode.denote {r with browser := false} = bothRun r := rfl

theorem translated_both :
    ScriptSyntax.translateBody {r with browser := false} {} {} (root allParts) =
      .ok (.body {code := bothCode}) :=
  by rfl

theorem compiled_empty :
    compiledRun δ {r with browser := false} {} (root allParts) [] {} false h final out ↔
      final = h ∧ out = .ok (.normal (some .undefined)) := by
  have code : Ecma262.Runtime.LoopAudit.compile {r with browser := false} {} (root allParts)
      [] {} false = .ok (.body {code := bothCode}) := by
    rfl
  rw [compiled_body code]
  exact EnvironmentRecords.finish_iff

theorem throw_get_failure (n : JSString) (strict : Bool) :
    Runs δ h (throwStatement r (.done (.ref ⟨.unresolved n,strict⟩))) final out ↔
      final = h ∧ out = .error (.fault .referenceError) := EnvironmentRecords.finish_iff

theorem catch_reference_error {o : ObjectId} (fresh : h.objects o = none) (n : JSString) :
    Runs δ h (tryStatement r (throwStatement r (.done (.ref ⟨.unresolved n,true⟩)))
      (some fun v => .done (.returnValue v)) none)
      (h.set o (errorCell (r.errorProto (.native .referenceError))))
      (.ok (.returnValue (.object o))) := by
  apply try_iff.mpr
  refine ⟨h.set o (errorCell (r.errorProto (.native .referenceError))),.throw (.object o),_,.returnValue (.object o),?_,?_,rfl,rfl⟩
  · apply record_iff.mpr
    exact .inr (.inr (.inr ⟨_,.referenceError,o,(throw_get_failure n true).mpr ⟨rfl,rfl⟩,
      fresh,rfl,rfl⟩))
  · exact ⟨_,_,.done,rfl,rfl⟩

theorem return_skips_handler (v : Value) (handler : Value → Statement) :
    Runs δ h (tryStatement r (.fail (.returned v)) (some handler)
      (some (.done (.normal (some .null))))) final out ↔
      final = h ∧ out = .ok (.returnValue v) := EnvironmentRecords.finish_iff

theorem replacement (v : Value) (name : JSString) :
    Runs δ h (tryStatement r (.done (.throw v)) none
      (some (breakStatement (some name)))) final out ↔
      final = h ∧ out = .ok (.breakLoop (some .undefined) (some name)) :=
  EnvironmentRecords.finish_iff

theorem failure_then_cleanup {ctx : ExecutionContext} {stack : ContextStack} {i : EnvId}
    (top : h.contexts = ctx :: stack) (free : h.envs i = none)
    (n : JSString) (initial replacement : Value) (unreachable : Statement) :
    let b : CatchParameter := ⟨[n],fun _ _ => .fail (.thrown replacement)⟩
    let before := enter h ctx stack i [n]
    Runs δ h (tryStatement r (.done (.throw initial)) (some (catchClause (some b) unreachable))
      (some (.done (.normal (some .null)))))
      {before with contexts := ctx :: stack} (.ok (.throw replacement)) := by
  intro b before
  exact failed_then_finally (i := i) (b := b) (after := before)
    (now := {ctx with lexical := some i}) (below := stack)
    (v := initial) (thrown := replacement) (c := .normal (some .null))
    (by simp [b]) ⟨_,_,.done,rfl,rfl⟩ top free .done rfl rfl ⟨_,_,.done,rfl,rfl⟩

theorem identifier_only (n : JSString) :
    allowed true true [n] [] [n] ∧ ¬allowed true false [n] [] [n] ∧
    ¬allowed false true [n] [] [n] ∧ ¬allowed true true [n] [n] [] ∧
    ¬allowed true false [n,n] [] [] := by simp [allowed]

end Checks.TryAudit
