module

public import Ecma262.Runtime.SuperAudit.Contains

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SuperAudit
open Grammar SourceCode

variable {tree : Node} {features : Features} {src : Source}
  {ts us : Stream} {ρ σ : Env} {xs : List Node}

/-- The source check occurs one node below the compiler check. These
three queries cross the Script/ScriptBody wrapper unchanged. -/
theorem script_wrapper (names : List JSString) :
    let body := Node.production .ScriptBody us σ xs
    let tree := Node.production .Script ts ρ [body]
    containsSymbol tree (.terminal "super") = containsSymbol body (.terminal "super") ∧
    containsNonterminal tree .NewTarget = containsNonterminal body .NewTarget ∧
    allPrivateIdentifiersValid tree names = allPrivateIdentifiersValid body names := by
  intro body tree
  constructor
  · change (containsSymbol body (.terminal "super") || false) = _
    exact Bool.or_false _
  constructor
  · change (containsNonterminal body .NewTarget || false) = _
    exact Bool.or_false _
  · change (allPrivateIdentifiersValid body names && true) = _
    exact Bool.and_true _

theorem module_wrapper (names : List JSString) :
    let body := Node.production .ModuleBody us σ xs
    let tree := Node.production .Module ts ρ [body]
    containsSymbol tree (.terminal "super") = containsSymbol body (.terminal "super") ∧
    containsNonterminal tree .NewTarget = containsNonterminal body .NewTarget ∧
    allPrivateIdentifiersValid tree names = allPrivateIdentifiersValid body names := by
  intro body tree
  constructor
  · change (containsSymbol body (.terminal "super") || false) = _
    exact Bool.or_false _
  constructor
  · change (containsNonterminal body .NewTarget || false) = _
    exact Bool.or_false _
  · change (allPrivateIdentifiersValid body names && true) = _
    exact Bool.and_true _

private def Clear (n : Node) : Prop :=
  containsSymbol n (.terminal "super") = false ∧
  containsNonterminal n .NewTarget = false ∧ allPrivateIdentifiersValid n [] = true

private theorem clear {n : Node}
    (h : ¬(containsSymbol n (.terminal "super") || containsNonterminal n .NewTarget ||
      !allPrivateIdentifiersValid n []) = true) : Clear n := by
  simpa [Clear,or_assoc] using h

private theorem top (ok : Accepted entry features src tree) :
    checkTopLevel entry tree = .ok () := by
  have checks := ok.errors
  simp only [SourceCode.check,checkMode,Bind.bind,Except.bind] at checks
  split at checks <;> first | contradiction | exact checks

private theorem script_top (checked : checkTopLevel .script tree = .ok ()) : Clear tree := by
  unfold checkTopLevel at checked
  split at checked <;> try contradiction
  · exact ⟨rfl,rfl,rfl⟩
  · simp only [Bind.bind,Except.bind] at checked
    split at checked <;> try contradiction
    split at checked <;> try contradiction
    rename_i clean
    unfold Clear
    rw [(script_wrapper []).1,(script_wrapper []).2.1,(script_wrapper []).2.2]
    exact clear clean

private theorem module_top (checked : checkTopLevel .module tree = .ok ()) : Clear tree := by
  unfold checkTopLevel at checked
  split at checked <;> try contradiction
  · exact ⟨rfl,rfl,rfl⟩
  · simp only [Bind.bind,Except.bind] at checked
    split at checked <;> try contradiction
    split at checked <;> try contradiction
    split at checked <;> try contradiction
    split at checked <;> try contradiction
    split at checked <;> try contradiction
    rename_i clean
    unfold Clear
    rw [(module_wrapper []).1,(module_wrapper []).2.1,(module_wrapper []).2.2]
    exact clear clean

theorem script (ok : Accepted .script features src tree) :
    containsNonterminal tree .SuperCall = false ∧
    containsNonterminal tree .SuperProperty = false ∧
    containsNonterminal tree .NewTarget = false ∧
    allPrivateIdentifiersValid tree [] = true := by
  obtain ⟨absent,rest⟩ := script_top (top ok)
  obtain ⟨call,property⟩ := noSuper ok.parsed absent
  exact ⟨call,property,rest⟩

theorem module (ok : Accepted .module features src tree) :
    containsNonterminal tree .SuperCall = false ∧
    containsNonterminal tree .SuperProperty = false ∧
    containsNonterminal tree .NewTarget = false ∧
    allPrivateIdentifiersValid tree [] = true := by
  obtain ⟨absent,rest⟩ := module_top (top ok)
  obtain ⟨call,property⟩ := noSuper ok.parsed absent
  exact ⟨call,property,rest⟩

end Ecma262.Runtime.SuperAudit
