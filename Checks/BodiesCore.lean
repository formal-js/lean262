import Ecma262.Runtime.StatementAudit.BodiesCore
import Checks.WhileAudit

namespace Checks.BodiesCore
open Ecma262 Ecma262.Runtime Ecma262.Grammar StatementAudit Bodies SourceCode ScriptSyntax
open Checks.ClassSyntax (MatchNT semi)
open Checks.ASI (lp rp whileTok doTok falsity)
open Checks.LoopAudit (falseExpr falseTest)
open Checks.WhileAudit (brk)
open ExpressionCoverage (core)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def cont : Token := {text := [99,111,110,116,105,110,117,101],leading := [32]}
def withT : Token := {text := [119,105,116,104]}
def throwT : Token := {text := [116,104,114,111,119]}
def debuggerT : Token := {text := [100,101,98,117,103,103,101,114]}
open Checks.PatternAudit (spacedThis)

def exit : MatchNT .Statement [brk,semi] := by
  intro ρ args rest out body more
  refine Derivation.call (part := [brk,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (by simp) ?_ rfl more
  prefixRule [brk,semi] leaving rest
  exact .word rfl (.word rfl .done)

def next : MatchNT .Statement [cont,semi] := by
  intro ρ args rest out body more
  refine Derivation.call (part := [cont,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by simp) ?_ rfl more
  prefixRule [cont,semi] leaving rest
  exact .word rfl (.word rfl .done)

def pause : MatchNT .Statement [debuggerT,semi] := by
  intro ρ args rest out body more
  refine Derivation.call (part := [debuggerT,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (by simp) ?_ rfl more
  prefixRule [debuggerT,semi] leaving rest
  exact .word rfl (.word rfl .done)

def expression : MatchNT .Statement [falsity,semi] := by
  intro ρ args rest out body more
  refine Derivation.call (part := [falsity,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl more
  prefixRule [falsity,semi] leaving rest
  exact .look rfl (falseExpr (rest := semi::rest) (.word rfl .done))

def thrown : MatchNT .Statement [throwT,spacedThis,semi] := by
  intro ρ args rest out body more
  refine Derivation.call (part := [throwT,spacedThis,semi]) (ts := rest)
    (r := ⟨[],[.call .ThrowStatement [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl more
  prefixRule [throwT,spacedThis,semi] leaving rest
  refine .word rfl (.noLT rfl ?_)
  refine Derivation.call (part := [spacedThis]) (ts := semi::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 20 prefixRule [spacedThis] leaving (semi::rest)
  exact .word (t := spacedThis) rfl .done

def post : Parse {} .DoWhileStatement [] [doTok,cont,semi,whileTok,lp,falsity,rp,semi] := by
  firstRule [doTok,cont,semi,whileTok,lp,falsity,rp,semi]
  exact .word rfl (next (rest := [whileTok,lp,falsity,rp,semi]) (.word rfl (.word rfl
    (falseExpr (rest := [rp,semi]) (.word rfl (.word rfl .done))))))

def pre : Parse {} .WhileStatement [] [whileTok,lp,falsity,rp,brk,semi] := by
  firstRule [whileTok,lp,falsity,rp,brk,semi]
  exact .word rfl (.word rfl
    (falseExpr (rest := [rp,brk,semi]) (.word rfl (exit (rest := []) .done))))

def withBody {xs : Grammar.Stream} (stmt : MatchNT .Statement xs) :
    Parse {} .WithStatement [] ([withT,lp,falsity,rp] ++ xs) := by
  unfold Parse
  rw [← List.append_nil ([withT,lp,falsity,rp] ++ xs)]
  firstRule ([withT,lp,falsity,rp] ++ xs)
  exact .word rfl (.word rfl
    (falseExpr (rest := rp :: (xs ++ [])) (.word rfl (stmt (rest := []) .done))))

theorem forms :
    [root Checks.LoopAudit.pre,Checks.WhileAudit.restored,root post,root pre,
      root (withBody pause), root (withBody expression), root (withBody thrown)].all
      (fun x => simpleBody x && core x) = true := by rfl

theorem flags (r : Realm) :
    ScriptSyntax.translateBody r {} {} (root pre) =
      .ok (.body (ScriptSyntax.loopBody (.while (.literal (.boolean false)) (.break none)) [])) ∧
    ScriptSyntax.translateBody r {} {} (root post) =
      .ok (.body (ScriptSyntax.loopBody (.doWhile (.continue none) (.literal (.boolean false))) [])) :=
  ⟨rfl,rfl⟩

theorem legal :
    validLabelsFor {} (root (withBody pause)) = true ∧
    validLabelsFor {strict := true} (root (withBody pause)) = false ∧
    validLabelsFor {} (root (withBody exit)) = false ∧
    validLabelsFor {} (root (withBody next)) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem with_expression {r : Realm} {opts : Options} {s : Site} {n y : Node}
    (ok : Accepted .script (sourceFeatures r opts) src n) (req : Request r n y s .WithStatement)
    (clean : core n = true) (leaf : s.tree = root (withBody expression)) :
    Local r opts (config r (base r) n) y s :=
  local_core ok req (by decide) clean (by rw [leaf];rfl)

end Checks.BodiesCore
