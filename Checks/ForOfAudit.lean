import Ecma262.Runtime.ForOfAudit
import Checks.LoopAudit
import Checks.StatementErrors

namespace Checks.ForOfAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Ecma262.Runtime.ForOfAudit
open Checks.ClassSyntax (MatchNT binding bindingC semi className varToken)
open Checks.ASI (lp rp forTok)
open Checks.PatternAudit (spacedThis rhs)
open Checks.LoopAudit (empty)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def inWord : Token := {text := [105,110], leading := [32]}
def ofWord : Token := {text := [111,102], leading := [32]}
def awaitWord : Token := {text := [97,119,97,105,116], leading := [32]}
def usingWord : Token := {text := [117,115,105,110,103], leading := [32]}

def forC : MatchNT .ForBinding [binding] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [binding]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  exact bindingC (rest := rest) .done

def right : MatchNT .AssignmentExpression [spacedThis] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [spacedThis]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 19 prefixRule [spacedThis] leaving rest
  exact .word (t := spacedThis) rfl .done

def asyncTokens := [forTok,awaitWord,lp,awaitWord,usingWord,binding,ofWord,spacedThis,rp,semi]

def asyncResource : Parse {} .ForInOfStatement [.on .Await] asyncTokens := by
  refine Derivation.call (part := asyncTokens) (ts := [])
    (r := ⟨[(.Await,true)],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (by simp; grind [bindArgs]) ?_ rfl .done
  refine .word (t := forTok) rfl (.word (t := awaitWord) rfl (.word (t := lp) rfl
    (.look rfl ?_)))
  refine Derivation.call (part := [awaitWord,usingWord,binding]) (ts := [ofWord,spacedThis,rp,semi])
    (r := ⟨[(.Using,true),(.Await,true)],_,.always⟩) (.tail _ (.tail _ (.head _)))
    (by intro p b mem; simp at mem; rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl) ?_ rfl (.word rfl ?_)
  · exact .word (t := awaitWord) rfl (.noLT rfl (.word (t := usingWord) rfl (.noLT rfl
      (forC (rest := [ofWord,spacedThis,rp,semi]) .done))))
  · exact right (rest := [rp,semi]) (.word rfl (empty (rest := []) .done))

def keysTokens := [forTok,lp,varToken,binding,inWord,spacedThis,rp,semi]

def keys : Parse {} .ForInOfStatement [] keysTokens := by
  refine Derivation.call (part := keysTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .word (t := forTok) rfl (.word (t := lp) rfl (.word (t := varToken) rfl
    (forC (rest := [inWord,spacedThis,rp,semi]) (.word rfl ?_))))
  refine Derivation.call (part := [spacedThis]) (ts := [rp,semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl (empty (rest := []) .done))
  exact right (rest := [rp,semi]) .done

variable (r : Realm)

def resourceTarget : IR.ForTarget := .lexical className true false (some .async)

theorem async_compiles :
    ScriptSyntax.translateBody r {} {} (root asyncResource) =
      .ok (.body (assembled {} .asyncValues (.declaration resourceTarget)
        rhs {code := .empty})) := by rfl

theorem enumerate_compiles :
    ScriptSyntax.translateBody r {} {} (root keys) =
      .ok (.body (assembled {} .keys (.variable className) rhs {code := .empty})) := by rfl

theorem refined_assignment :
    ScriptSyntax.translateBody r {} {} (Checks.PatternAudit.replaceArray (root Checks.PatternAudit.loop)) =
      .ok (.body (assembled {} .values (.assign Checks.PatternAudit.emptyPattern)
        rhs {code := .empty})) := by rfl

theorem initializer_compiles :
    ScriptSyntax.translateBody r Checks.StatementErrors.legacy {} (root Checks.StatementErrors.initialized) =
      .ok (.body (ScriptSyntax.initializedForIn Checks.StatementErrors.name rhs rhs
        {code := .empty})) := by rfl

variable {δ : Dispatch} {outer : Option EnvId} {stmt : Statement} {it : IteratorRecord}
    {labels : List JSString} {w : Option AwaitOp} {prior value : Value} {target : ForTarget}
    {h mid last final : Heap}

theorem enumeration_exits_without_close
    (item : next δ r it .enumerate h mid (.ok (some value)))
    (ran : targetStep δ r outer target value stmt w mid final (.ok (.breakLoop none none))) :
    Trace δ r outer target stmt it .enumerate labels w prior h final
      (.ok (.breakLoop (some prior) none)) :=
  ForOfAudit.exit item ran (by simp [Runtime.LoopAudit.Advances]) ⟨rfl,rfl⟩

theorem continue_outer_closes {name : JSString}
    (item : next δ r it .iterate h mid (.ok (some value)))
    (ran : targetStep δ r outer target value stmt w mid last
      (.ok (.continueLoop none (some name))))
    (outside : name ∉ labels)
    (closed : DestructuringAudit.cleanup δ it last final (.ok none)) :
    Trace δ r outer target stmt it .iterate labels w prior h final
      (.ok (.continueLoop (some prior) (some name))) :=
  ForOfAudit.exit item ran outside ⟨_,_,closed,rfl,rfl⟩

theorem pattern_failure {reason : Value} (bind : Value → Program Unit)
    (item : next δ r it .iterate h mid (.ok (some value)))
    (failed : Runs δ mid (bind value) last (.error (.thrown reason)))
    (cleanupError : DestructuringAudit.cleanup δ it last final (.error err)) :
    Trace δ r outer (.pattern bind) stmt it .iterate labels w prior h final (.ok (.throw reason)) := by
  apply ForOfAudit.exit (c := .throw reason) item
  · exact ⟨_,.error (.thrown reason),.inr ⟨_,failed,rfl⟩,rfl,rfl⟩
  · simp [Runtime.LoopAudit.Advances]
  · exact ⟨_,_,cleanupError,rfl,rfl⟩

theorem different_rejections (pending rejected : Value) :
    resumeNext r outer target stmt it labels w prior (.error (.thrown rejected)) =
      .fail (.thrown rejected) ∧
    resumeExit r outer target stmt it labels w (.throw pending) (.error (.thrown rejected)) =
      .done (.throw pending) ∧
    resumeExit r outer target stmt it labels w (.returnValue pending) (.error (.thrown rejected)) =
      .done (.throw rejected) :=
  ⟨reject_next _,resume_throw _ _,resume_rejected (by simp) _⟩

end Checks.ForOfAudit
