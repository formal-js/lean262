module

public import Ecma262.Runtime.Modules

@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar Grammar.SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The grammar's top-level check and the compiler's second name check
agree, including synthetic default names not allocated as bindings. -/
theorem validateNames {tree : Node} (checked : checkTopLevel .module tree = .ok ()) :
    ∃ entries, moduleSyntax tree = .ok entries ∧
      ModuleBody.validateNames entries tree = .ok .unit := by
  unfold checkTopLevel at checked
  split at checked <;> try contradiction
  · exact ⟨{},rfl,rfl⟩
  · rename_i ts ρ us σ xs _
    let body := Node.production .ModuleBody us σ xs
    let root := Node.production .Module ts ρ [body]
    cases raw : moduleSyntax root with
    | error e =>
      unfold root body at raw
      simp only [raw,Bind.bind,Except.bind] at checked
      contradiction
    | ok entries =>
      refine ⟨entries,rfl,?_⟩
      change ModuleBody.validateNames entries root = .ok .unit
      unfold ModuleBody.validateNames
      rw [show lexicallyDeclaredNames root = lexicallyDeclaredNames body by rfl,
        show varDeclaredNames root = varDeclaredNames body by rfl]
      unfold root body at *
      simp only [raw,Bind.bind,Except.bind] at checked ⊢
      split at checked <;> try contradiction
      split at checked <;> try contradiction
      split at checked <;> try contradiction
      simp_all; rfl

end Ecma262.Runtime.ImportAudit
