import Ecma262.Runtime.ExportAudit
import Checks.ModuleSyntax

namespace Checks.ExportAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExportAudit
open Checks.ModuleSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The existing class-declaration derivation is used under the real
Module, ModuleBody, ModuleItemList and ModuleItem productions. -/
def defaultClassModule : Parse cfg .Module [] defaultClass := by
  refine Derivation.call (part := defaultClass) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := defaultClass) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := defaultClass) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := defaultClass) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) namedClass rfl .done

theorem class_validation :
    let tree := root defaultClassModule
    moduleSyntax tree = .ok (defaultSyntax x) ∧
    lexicallyDeclaredNames tree = .ok [x,syntheticDefault] ∧
    varDeclaredNames tree = .ok [] ∧
    SourceCode.checkTopLevel .module tree = .ok () ∧
    ModuleBody.validateNames (defaultSyntax x) tree = .ok .unit ∧
    (defaultSyntax x).validNames [x] [] = false := by
  intro tree
  exact ⟨rfl,rfl,rfl,rfl,default_validated (by decide) rfl rfl,rfl⟩

theorem class_code (r : Realm) :
    ∃ code, ModuleBody.compile r (root defaultClassModule) = .ok code ∧
      code.entries = defaultSyntax x ∧ code.declarations = [.lexical [x] false] ∧
      code.variables = [] := by
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem class_early_errors : SourceCode.check .module {} (root defaultClassModule) = .ok () := by
  have ready : fullyRefined (root defaultClassModule) = true := rfl
  unfold SourceCode.check SourceCode.checkMode SourceCode.checkTreeMode
  rw [Supplemental.normalize_complete ready]
  rfl

def z : JSString := ⟨[122],by decide⟩

/-- A local export and two imported bindings are interleaved with a
star and direct namespace re-export. Each table preserves its own order.
The same local is exported under two distinct external names. -/
theorem mixed (a b : ModuleRequest) :
    let imports : List ImportEntry := [⟨b,.namespaceObject,x⟩,⟨a,.named moduleDefault,p⟩]
    let exports : List ExportEntry := [.localBinding x p,.star a,
      .localBinding z x,.indirect a .namespaceObject syntheticDefault,
      .localBinding p moduleDefault,.localBinding x JSString.empty,.star b]
    let s : ModuleResolution.SourceEntries :=
      ⟨[(z,x)],[(b,.namespaceObject,p),(a,.namespaceObject,syntheticDefault),
        (a,.named moduleDefault,moduleDefault),(b,.namespaceObject,JSString.empty)],[a,b]⟩
    Scan imports exports {} (encode s) ∧
      ModuleResolution.sourceEntries (partitionExports imports exports) = some s := by
  intro imports exports s
  have eq : partitionExports imports exports = encode s := rfl
  exact ⟨eq ▸ partition_scan _ _,eq.symm ▸ encode_valid s⟩

theorem reserved_alias_allowed :
    rejectedName moduleDefault = true ∧
    Binding.allowed ⟨x,moduleDefault,false⟩ = true ∧
    Binding.allowed ⟨moduleDefault,x,false⟩ = false ∧
    Binding.allowed ⟨x,p,true⟩ = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem failure_before_binding {δ : Dispatch} {r : Realm} {h : Heap} {err : Abrupt}
    (x : Syntax.Expr) (unnamed : x.named r = none) (fails : x.eval r = .endWith (.error err)) :
    Runs δ h ((expressionBody x).run r) h (.error err) := by
  change Runs δ h (ModuleBody.defaultExpression r x) h (.error err)
  unfold ModuleBody.defaultExpression
  rw [IR.Expr.rhs_eq,unnamed]
  change Runs δ h (Program.bind (Program.bind (x.eval r) (getValue r)) _) h _
  rw [fails]
  exact .done

theorem class_document : ∃ xs, Document (root defaultClassModule) xs ∧ Assembly xs (defaultSyntax x) := by
  obtain ⟨xs,doc⟩ := generated_module defaultClassModule
  exact ⟨xs,doc,doc.assemble class_validation.1⟩

end Checks.ExportAudit
