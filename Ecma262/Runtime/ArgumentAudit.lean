module

public import Ecma262.Runtime.ArgumentAudit.Refinement
public import Ecma262.Runtime.ArgumentAudit.Calls

@[expose] public section

namespace Ecma262.Runtime.ArgumentAudit
open Grammar ASI ScriptSyntax ReferenceRecords

/-- ArgumentListEvaluation starting from the same translation used
inside a Script. A translation gap is not a JavaScript exception. -/
def Evaluates (δ : Dispatch) (r : Realm) (opts : Options) (cfg : Config)
    (tree : Node) (path : List Nat) : Effect (List Value) := fun h final out =>
  ∃ items, translateBody r cfg opts tree path = .ok (.part (.arguments items)) ∧
    Runs δ h (argumentListEvaluation r (IR.Arg.denoteAll r items)) final out

theorem Layout.execution (layout : Layout tree path args) (ready : runtimeCoversReady tree = true)
    (inputs : Compiles r opts cfg f args) (δ : Dispatch) :
    Evaluates δ r opts cfg tree path = arguments δ r (IR.Arg.denoteAll r (args.map (item f))) [] := by
  funext h final out
  apply propext
  unfold Evaluates
  rw [layout.compiled ready inputs]
  constructor
  · rintro ⟨items,e,run⟩
    cases e
    exact arguments_iff.mp run
  · exact fun steps => ⟨_,rfl,arguments_iff.mpr steps⟩

/-- Every refined source derivation under either goal exposes the
list of AssignmentExpression occurrences. Only translation of those
operands at the individual paths is assumed. The effect equality covers
every initial and final heap and both normal and abrupt completions. -/
theorem source (d : RefinedText c goal params text tree)
    (kind : goal = .Arguments ∨ goal = .ArgumentList) (path : List Nat) :
    ∃ args, Layout tree path args ∧ Assignments args ∧
      ∀ δ r opts cfg f, Compiles r opts cfg f args →
        Evaluates δ r opts cfg tree path = arguments δ r (IR.Arg.denoteAll r (args.map (item f))) [] := by
  obtain ⟨args,layout,valid⟩ := fromText d kind path
  exact ⟨args,layout,valid,fun δ _ _ _ _ inputs => layout.execution d.ready inputs δ⟩

end Ecma262.Runtime.ArgumentAudit
