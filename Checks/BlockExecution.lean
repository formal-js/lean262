import Ecma262.Runtime.BlockExecution

namespace Checks.BlockExecution

open Ecma262 Ecma262.Runtime Ecma262.Runtime.BlockExecution
open Ecma262.Runtime.EnvironmentRecords (store)

variable {h : Heap} {r : Realm} {ctx : ExecutionContext} {rest : ContextStack}

def nest (r : Realm) : Nat → Statement
  | 0 => emptyStatement
  | depth + 1 => blockStatement r [] [nest r depth] false (some (await r))

theorem quiet (r : Realm) (depth : Nat) : Quiet r (nest r depth) := by
  induction depth with
  | zero => exact .empty
  | succ n ih =>
    apply Quiet.block [nest r n]
    simpa using ih

theorem finite (r : Realm) (depth : Nat) : Budget (nest r depth) depth := by
  induction depth with
  | zero => exact empty_budget
  | succ n ih =>
    have nil : Budget (sequence []) 0 := empty_budget
    exact block_budget (sequence_budget ih nil) r false (some (await r))

theorem finite_heap (δ : Dispatch) (r : Realm) (ids : List EnvId) (held : Reserved h ids)
    (active : h.contexts ≠ []) :
    ∃ final, Runs δ h (nest r ids.length) final (.ok (.normal none)) ∧
      final.contexts = h.contexts ∧ final.objects = h.objects ∧
      (∀ i e, h.envs i = some e → final.envs i = some e) := by
  obtain ⟨final,run,kept,_⟩ := finite r ids.length δ h ids active held (Nat.le_refl _)
  have objects := congrArg Heap.objects kept.unchanged
  exact ⟨final,run,kept.contexts,objects,fun _ _ found => kept.old found⟩

/-- In {{;}} the first fresh environment encloses the second. The outer
block resumes with its own lexical environment before leaving the block. -/
theorem two_levels (δ : Dispatch) (r : Realm) (stack : h.contexts = ctx :: rest)
    (held : Reserved h [i,j]) :
    let outer := store h i (.declarative (.create ctx.lexical))
    let inner := store outer j (.declarative (.create (some i)))
    Runs δ h (nest r 2) inner (.ok (.normal none)) ∧
      inner.envs i = some (.declarative (.create ctx.lexical)) ∧
      inner.envs j = some (.declarative (.create (some i))) := by
  let first := enter h ctx rest i
  let second := enter first (inside ctx i) rest j
  have freshI := held.free i (.head _)
  have freshJ : first.envs j = none := (held.tail ctx.lexical).free j (.head _)
  have step : Runs δ first (nest r 1) {second with contexts := inside ctx i :: rest}
      (.ok (.normal none)) := by
    rw [nest,nest]
    exact block_cons (final := second) (h := first) (i := j) (stmt := emptyStatement)
      (items := []) (ctx := inside ctx i) (rest := rest) rfl freshJ .done .refl
  have kept : Preserved first {second with contexts := inside ctx i :: rest} :=
    .alloc .refl freshJ (some i)
  have both : Runs δ h (nest r 2) {second with contexts := ctx :: rest} (.ok (.normal none)) := by
    rw [nest]
    exact block_cons (final := {second with contexts := inside ctx i :: rest}) (stmt := nest r 1)
      (items := []) stack freshI (sequence_cons (items := []) step .done) kept
  have other : i ≠ j := by simpa using held.unique
  have restored : {second with contexts := ctx :: rest} =
      store (store h i (.declarative (.create ctx.lexical))) j (.declarative (.create (some i))) := by
    simp only [second,first,enter,inside,store,← stack]
  rw [restored] at both
  refine ⟨both,?_,?_⟩
  · rw [EnvironmentRecords.elsewhere other]
    exact EnvironmentRecords.at_store
  · exact EnvironmentRecords.at_store

theorem script_preserves_global (δ : Dispatch) (id depth : Nat)
    (global : h.envs r.globalEnv = some (.global g)) (fresh : Supply h) :
    ∃ final, Runs δ h (scriptEvaluation r id {run := nest r depth}) final
        (.ok (.normal (some .undefined))) ∧
      final.envs r.globalEnv = some (.global g) ∧ final.contexts = h.contexts ∧ Supply final := by
  obtain ⟨final,run,kept⟩ := script (body := {run := nest r depth}) δ id (.inl (quiet r depth))
    rfl rfl rfl fresh
  exact ⟨final,run,kept.old global,kept.contexts,kept.supply fresh⟩

theorem empty_script (δ : Dispatch) (h : Heap) (r : Realm) (id : Nat) :
    Runs δ h (scriptEvaluation r id {run := .done (.normal (some .undefined))})
      h (.ok (.normal (some .undefined))) := by
  apply withContext_restores (h' := {h with contexts := scriptContext r id :: h.contexts})
  apply complete
  exact .done

end Checks.BlockExecution
