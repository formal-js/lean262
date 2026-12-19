import Ecma262.Runtime.ExpressionCoverage.ObjectMethods.Module
import Ecma262.Runtime.ModuleCoverage.Expressions.Input
import Checks.MethodDefinitionAudit
import Checks.Declarations

namespace Checks.ModuleMethods
open Ecma262 Grammar SourceCode Runtime Runtime.AnnexC StrictMode ScriptSyntax ExpressionCoverage
open Runtime.ModuleCoverage.Expressions (context)
open Checks.ModuleSyntax (cfg nameX identifierToken)
open Checks.Declarations (lp rp lb rb awaitTok)
open Checks.MethodDefinitionAudit (setT)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- Any actual occurrence at the module goal supplies both strictness
and the retained grammar witness needed by the method translator. -/
theorem at_method {r : Realm} {opts : Options} {src : Source} {n : Node}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {path : List Nat}
    (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some (.production .MethodDefinition ts ρ xs))
    (ih : Smaller (context r opts) (.production .MethodDefinition ts ρ xs))
    (yes : ObjectMethods.Returns.plain (.production .MethodDefinition ts ρ xs) = true) :
    Objects.Method (context r opts) (.production .MethodDefinition ts ρ xs) :=
  ObjectMethods.method_module (ModuleCoverage.Expressions.input ok found) ok found
    (AnnexC.inherited found false) rfl ih yes

abbrev Binder (t : Token) :=
  ∀ {ρ args rest out body}, Derivation cfg (productions cfg) ρ body rest out →
    Derivation cfg (productions cfg) ρ (.call .BindingIdentifier args :: body) (t :: rest) out

def bindAwait : Binder awaitTok := by
  intro ρ args rest out body more
  exact Derivation.call (part := [awaitTok]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.word rfl .done) rfl more

def bindX : Binder nameX := by
  intro ρ args rest out body more
  refine Derivation.call (part := [nameX]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  exact Derivation.call (part := [nameX]) (ts := rest) (r := ⟨[],_,_⟩)
    (.head _) (by simp) (.token (t := nameX) (identifierToken _) .done) rfl .done

def tokens (t : Token) := [setT,nameX,lp,t,rp,lb,rb]

def setter {t : Token} (binder : Binder t) : Parse cfg .MethodDefinition [.on .Await] (tokens t) := by
  refine Derivation.call (part := tokens t) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp) (.word rfl ?_) rfl .done
  refine Derivation.call (part := [nameX]) (ts := [lp,t,rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · iterate 2 prefixRule [nameX] leaving [lp,t,rp,lb,rb]
    exact .token (t := nameX) (identifierToken _) .done
  refine Derivation.call (part := [t]) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl (.word rfl ?_))
  · iterate 3 prefixRule [t] leaving [rp,lb,rb]
    exact binder (rest := [rp,lb,rb]) (.skip .done)
  refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [] leaving [rb]
  exact .skip .done

def good := root (setter bindX)
def bad := root (setter bindAwait)

/-- The setter grammar turns off Await for its FormalParameter. The
module goal independently disallows the binding even in this case. -/
theorem goal_matters (r : Realm) :
    ObjectMethods.Returns.plain bad = true ∧
    validStatements cfg false false bad = .error .syntaxError ∧
    validStatements {strict := true} false false bad = .ok () ∧
    translateBody r cfg {} bad = .error .syntaxError ∧
    (translateBody r {strict := true} {} bad).isOk = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem accepted_name (r : Realm) (path : List Nat) :
    ObjectMethods.Returns.plain good = true ∧
    validStatements cfg false false good = .ok () ∧
    (translateBody r cfg {} good path).isOk = true := ⟨rfl,rfl,rfl⟩

theorem excluded {n : Node} {src : Source} {a : List Nat} {features : Features}
    (ok : Accepted .module features src n) (found : occurrence n a = some bad) : False := by
  let b := Checks.ClassSyntax.atPath bad [0,0,0,0,3]
  have site : occurrence bad [3,0,0,0,0] = some b := rfl
  have checked := ModuleParameters.statement ok (occurrence_append found site)
  contradiction

end Checks.ModuleMethods
