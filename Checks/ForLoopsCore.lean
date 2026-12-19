import Ecma262.Runtime.StatementAudit.ForLoopsCore
import Checks.BodiesCore
import Checks.ForOfAudit

namespace Checks.ForLoopsCore
open Ecma262 Ecma262.Runtime Ecma262.Grammar StatementAudit ForLoops SourceCode ScriptSyntax
open Checks.ClassSyntax (MatchNT binding bindingC semi className eqToken)
open Checks.ASI (lp rp forTok)
open Checks.PatternAudit (thisT thisRhs rhs)
open Checks.BodiesCore (exit)
open Checks.WhileAudit (brk)
open Checks.ForOfAudit (usingWord)
open ExpressionCoverage (core)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def resourceHead := [usingWord,binding,eqToken,thisT,semi]

def resource : MatchNT .LexicalDeclaration resourceHead := by
  intro ρ args rest out body next
  refine Derivation.call (part := resourceHead) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  prefixRule resourceHead leaving rest
  refine .word (t := usingWord) rfl (.noLT rfl ?_)
  refine Derivation.call (part := [binding,eqToken,thisT]) (ts := semi :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [binding,eqToken,thisT] leaving (semi :: rest)
  refine bindingC (rest := eqToken :: thisT :: semi :: rest) (.take ?_)
  prefixRule [eqToken,thisT] leaving (semi :: rest)
  exact .word rfl (thisRhs (rest := semi::rest) .done)

def tokens := [forTok,lp] ++ resourceHead ++ [semi,rp,brk,semi]

/-- for (using C = this;;) break; -/
def loop : Parse {} .ForStatement [] tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  exact .word (t := forTok) rfl (.word (t := lp) rfl
    (resource (rest := [semi,rp,brk,semi]) (.skip (.word rfl (.skip (.word rfl (exit (rest := []) .done)))))))

theorem acceptedForms :
    [root loop,root Checks.LoopAudit.localFor,root Checks.ASI.forLoop,root Checks.ForOfAudit.keys,
      root Checks.ForOfAudit.asyncResource,root Checks.StatementErrors.initialized,
      Checks.PatternAudit.replaceArray (root Checks.PatternAudit.loop)].all
      (fun x => simpleTree x && core x) = true := by rfl

theorem resource_compiles (r : Realm) :
    ScriptSyntax.translateBody r {} {} (root loop) =
      .ok (.body (Runtime.LoopAudit.classic {}
        (.lexical (DeclarationAudit.lexicalBody false .resource
          [([className],.identifier className (some rhs.code))])) none none
          {code := .break none,freeBreak := true})) := by rfl

variable {r : Realm} {opts : Options} {n y : Node} {s : Site}

theorem classic (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ForStatement)
    (covered : core n = true) (leaf : s.tree = root loop) :
    Local r opts (config r (base r) n) y s :=
  local_core ok req (.inl rfl) (.of_core covered) (by rw [leaf];rfl)

theorem assignment (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ForInOfStatement)
    (covered : ExpressionCoverage.Script.covers n = true)
    (leaf : s.tree = Checks.PatternAudit.replaceArray (root Checks.PatternAudit.loop)) :
    Local r opts (config r (base r) n) y s :=
  local_core ok req (.inr rfl) (ExpressionCoverage.Script.supply ok covered) (by rw [leaf];rfl)

end Checks.ForLoopsCore
