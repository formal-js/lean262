import Ecma262.Runtime.StatementAudit.ClassesCore
import Checks.ClassSupport
import Checks.ClassAudit

namespace Checks.ClassesCore
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.StatementAudit
open Checks.ClassSyntax (keyword binding bindingC left right className atPath semi singleton appendElement)
open Checks.ClassAudit (extendsT)
open Checks.ClassSupport (emptyElement classPath)
open Checks.PatternAudit (spacedThis rhs)
open ExpressionCoverage (core)
open ScriptSyntax SourceCode

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

def tailTokens := [extendsT,spacedThis,left,semi,semi,right]
def tokens := keyword :: binding :: tailTokens

/-- The declaration contains both a nonempty heritage and an arbitrarily
extensible left-recursive list of empty elements. -/
def script : Parse {} .Script [] tokens := by
  firstRule tokens
  refine .take ?_
  iterate 2 firstRule tokens
  iterate 2
    refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule tokens
  refine .word (t := keyword) rfl (bindingC (rest := tailTokens) ?_)
  firstRule tailTokens
  refine .take ?_
  refine Derivation.call (part := [extendsT,spacedThis]) (ts := [left,semi,semi,right])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word (t := extendsT) rfl ?_)
    rfl (.word rfl (.take ?_))
  · iterate 4 prefixRule [spacedThis] leaving [left,semi,semi,right]
    exact .word (t := spacedThis) rfl .done
  · exact Derivation.call (part := [semi,semi]) (ts := [right]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp)
      (appendElement (singleton emptyElement) emptyElement (rest := [right]) .done)
      rfl (.word rfl .done)

def tree := root script
def declaration := atPath tree classPath
def first := atPath tree ([0,0,0,2,2] ++ classPath)
def second := atPath tree ([1,0,2,2] ++ classPath)

theorem shape :
    core declaration = true ∧ Classes.simpleTree declaration = true ∧
    declaration.contains .ClassHeritage = true ∧ classElements declaration = [first,second] ∧
    StrictMode.atPath false tree (classPath.reverse ++ [2,0,1]) = some true ∧
    Classes.simpleTree (atPath (root Checks.ClassSyntax.mixedScript) classPath) = false ∧
    SourceCode.check .script {} tree = .ok () := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem emitted (r : Realm) (opts : Options) (path : List Nat) :
    let built := ClassAudit.syntaxTree r {} declaration (some rhs.code) [⟨first,.empty⟩,⟨second,.empty⟩]
    LoopAudit.compile r opts declaration path {} false =
      .ok (.body (ClassAudit.body {} declaration (some rhs.code) [⟨first,.empty⟩,⟨second,.empty⟩]
        (some className))) ∧
      ClassAudit.Corresponds built declaration ∧ boundNames declaration = .ok [className] := by
  exact ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem accepted_site {r : Realm} {opts : Options} {s : Site} {n y : Node}
    (ok : Accepted .script (sourceFeatures r opts) src n) (req : Request r n y s .ClassDeclaration)
    (leaf : s.tree = declaration) :
    Local r opts (config r (base r) n) y s :=
  Classes.local_core ok req rfl (by rw [leaf]; exact shape.1) (by rw [leaf]; exact shape.2.1)

end Checks.ClassesCore
