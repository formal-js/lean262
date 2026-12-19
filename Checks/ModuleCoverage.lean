import Ecma262.Runtime.ModuleCoverage.Header
import Checks.ModuleSyntax

namespace Checks.ModuleCoverage
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ModuleCoverage
open Checks.ModuleSyntax

set_option maxRecDepth 12288
set_option maxHeartbeats 2200000

def forwarding := [kwExport,star,kwFrom,literal,semi]

def reexport (env : Env) :
    Derivation cfg (productions cfg) env [.call .ModuleItem []] forwarding [] := by
  refine Derivation.call (part := forwarding) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := forwarding) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := kwExport) rfl ?_) rfl .done
  refine Derivation.call (part := [star]) (ts := [kwFrom,literal,semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := star) rfl .done) rfl ?_
  refine Derivation.call (part := [kwFrom,literal]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := kwFrom) rfl ?_) rfl (.skip (.word (t := semi) rfl .done))
  exact Derivation.call (part := [literal]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := literal) (stringToken _) .done) rfl .done

def mixed : Parse cfg .Module [] (sideEffect ++ forwarding) := by
  refine Derivation.call (part := sideEffect ++ forwarding) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := sideEffect ++ forwarding) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := sideEffect ++ forwarding) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact Derivation.call (part := sideEffect) (ts := forwarding) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (sideEffectItem _ forwarding) rfl (reexport _)

def entries : Grammar.ModuleSyntax := {requests := [⟨p,[]⟩],exports := [.star ⟨p,[]⟩]}

theorem headers : HeaderOnly (root mixed) := by
  intro x mem
  change List.Mem _ [_ , _] at mem
  cases mem with
  | head => rfl
  | tail _ rest => cases rest with
    | head => rfl
    | tail _ last => cases last

theorem compile (r : Realm) (opts : ScriptSyntax.Options) :
    SourceCode.check .module (sourceFeatures r opts) (root mixed) = .ok () ∧
    moduleSyntax (root mixed) = .ok entries ∧
    ModuleBody.compile r (root mixed) opts =
      .ok {entries,declarations := [],variables := [],run := .done (.normal (some .undefined))} :=
  ⟨rfl,rfl,rfl⟩

end Checks.ModuleCoverage
