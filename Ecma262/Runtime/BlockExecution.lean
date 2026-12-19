module

public import Ecma262.Runtime.BlockExecution.Statements
public import Ecma262.Runtime.Script

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BlockExecution

variable {r : Realm} {h final : Heap} {body : BodyCode} {δ : Dispatch}

theorem declarations_empty (i : EnvId) :
    globalDeclarationInstantiation i [] [] [] = .done () := rfl

private theorem script_step (id : Nat)
    (lexical : body.lexical = []) (variables : body.variables = []) (legacy : body.legacySites = [])
    (run : Runs δ {h with contexts := scriptContext r id :: h.contexts} body.run final (.ok result))
    (answer : result = .normal none ∨ result = .normal (some .undefined)) :
    Runs δ h (scriptEvaluation r id body) {final with contexts := h.contexts}
      (.ok (.normal (some .undefined))) := by
  apply withContext_restores
  apply complete
  simp only [lexical,variables,legacy,declarations_empty,Bind.bind]
  apply Runs.bind_normal (a := ()) (h' := {h with contexts := scriptContext r id :: h.contexts}) .done
  apply Runs.bind_normal run
  rcases answer with rfl|rfl <;> exact .done

/-- A script without declarations or legacy sites accesses no global
bindings during declaration instantiation. The proof therefore applies
to every ordinary global environment and makes no heap-shape assumption
on it. WithContext restores even an empty caller stack. -/
theorem script_finite (id : Nat)
    (code : Quiet r body.run ∨ body.run = .done (.normal (some .undefined)))
    (lexical : body.lexical = []) (variables : body.variables = []) (legacy : body.legacySites = []) :
    ∃ n, ∀ (δ : Dispatch) (h : Heap) (ids : List EnvId), Reserved h ids → n ≤ ids.length →
      ∃ final, Runs δ h (scriptEvaluation r id body) final (.ok (.normal (some .undefined))) ∧
        Preserved h final ∧ Reserved final (ids.drop n) := by
  rcases code with quiet|empty
  · obtain ⟨n,plan⟩ := quiet.finite
    refine ⟨n,?_⟩
    intro δ h ids held size
    let stack := scriptContext r id :: h.contexts
    obtain ⟨final,run,kept,left⟩ := plan δ _ ids (by simp [stack]) (held.reframe stack) size
    exact ⟨_,script_step id lexical variables legacy run (.inl rfl),kept.reframe h.contexts,
      left.reframe h.contexts⟩
  · refine ⟨0,?_⟩
    intro δ h ids held _
    have run : Runs δ {h with contexts := scriptContext r id :: h.contexts} body.run
        {h with contexts := scriptContext r id :: h.contexts} (.ok (.normal (some .undefined))) := by
      rw [empty]; exact .done
    exact ⟨h,script_step (final := {h with contexts := scriptContext r id :: h.contexts}) id lexical variables legacy run (.inr rfl),.refl,held⟩

theorem script (δ : Dispatch) (id : Nat)
    (code : Quiet r body.run ∨ body.run = .done (.normal (some .undefined)))
    (lexical : body.lexical = []) (variables : body.variables = []) (legacy : body.legacySites = [])
    (fresh : Supply h) :
    ∃ final, Runs δ h (scriptEvaluation r id body) final (.ok (.normal (some .undefined))) ∧
      Preserved h final := by
  obtain ⟨n,plan⟩ := script_finite id code lexical variables legacy
  obtain ⟨ids,size,held⟩ := fresh.reserve n
  obtain ⟨final,run,kept,_⟩ := plan δ h ids held (by omega)
  exact ⟨final,run,kept⟩

end Ecma262.Runtime.BlockExecution
