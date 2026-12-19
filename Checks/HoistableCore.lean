import Ecma262.Runtime.StatementAudit.Hoistable.Core
import Checks.HoistableSupport
import Checks.LabelledSupport
import Checks.FunctionDefinitionAudit
import Checks.GeneratorSyntax

namespace Checks.HoistableCore
open Ecma262 Ecma262.Grammar Ecma262.Runtime StatementAudit ScriptSyntax SourceCode
open Checks.Generators (fn lp rp lb rb)
open Checks.ClassSyntax (binding bindingC)
open Checks.ParameterErrors (x firstX emptyPattern left right comma)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {n y : Node} {s : Site}

def trailing : Parse {} .FunctionDeclaration [] [fn,binding,lp,x,comma,rp,lb,rb] := by
  firstRule [fn,binding,lp,x,comma,rp,lb,rb]
  refine .word rfl (bindingC (rest := [lp,x,comma,rp,lb,rb]) (.word rfl ?_))
  refine Derivation.call (part := [x,comma]) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp)
    (firstX (rest := [comma,rp,lb,rb]) (.word rfl .done)) rfl (.word rfl (.word rfl ?_))
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [] leaving [rb]
  exact .skip .done

def pattern : Parse {} .FunctionDeclaration [] [fn,binding,lp,left,right,rp,lb,rb] := by
  firstRule [fn,binding,lp,left,right,rp,lb,rb]
  refine .word rfl (bindingC (rest := [lp,left,right,rp,lb,rb]) (.word rfl ?_))
  refine Derivation.call (part := [left,right]) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl (.word rfl (.word rfl ?_))
  · prefixRule [left,right] leaving [rp,lb,rb]
    exact emptyPattern (rest := [rp,lb,rb]) .done
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [] leaving [rb]
  exact .skip .done

theorem declarations (async gen : Bool) :
    Hoistable.simpleTree (root (HoistableSupport.parse async gen)) = true ∧
    Hoistable.simpleTree (root trailing) = true ∧
    Hoistable.simpleTree (root pattern) = false ∧
    Hoistable.simpleTree (root Checks.FunctionDefinitionAudit.ordinary) = false ∧
    Hoistable.simpleTree (root Checks.FunctionDefinitionAudit.exported) = false ∧
    Hoistable.simpleTree (root Checks.GeneratorSyntax.syncDeclaration) = false ∧
    Hoistable.simpleTree (root Checks.GeneratorSyntax.asyncDeclaration) = false := by
  cases async <;> cases gen <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem labels (twice : Bool) :
    Labelled.simpleTree (LabelledSupport.site twice).tree = true ∧
    Labelled.simpleTree (root Checks.LabelAudit.decl) = false ∧
    Labelled.simpleTree (root Checks.LabelAudit.bare) = false := by
  cases twice <;> exact ⟨rfl,rfl,rfl⟩

theorem direct (async gen : Bool) (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s (Hoistable.goal async gen))
    (eq : s.tree = root (HoistableSupport.parse async gen)) :
    Local r opts (config r (base r) n) y s :=
  Hoistable.local_core ok req (by cases async <;> cases gen <;> decide)
    (by rw [eq]; exact (declarations async gen).1)

theorem labelled (twice : Bool) (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LabelledStatement)
    (eq : s.tree = (LabelledSupport.site twice).tree) :
    Local r opts (config r (base r) n) y s :=
  Labelled.local_core ok req rfl (by rw [eq]; exact (labels twice).1)

end Checks.HoistableCore
