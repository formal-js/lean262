module

public import Ecma262.Runtime.WhileAudit.Enclosing

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.WhileAudit
open Grammar ScriptSyntax LoopAudit ReferenceRecords
set_option maxRecDepth 8192

variable {p : Phase} {tree test stmt : Node} {r : Realm} {cfg : Config}
    {opts : Options} {path : List Nat} {e : Syntax.Expr} {s : ScriptBody}
    {δ : Dispatch} {h final : Heap} {out : Outcome Completion} {labels : List JSString}

/-- Compile at the given source position and execute inside the given
label context. An unsupported translation is not a runtime failure. -/
def SourceRuns (δ : Dispatch) (r : Realm) (opts : Options) (cfg : Config)
    (tree : Node) (path : List Nat) (labels : List JSString) : Effect Completion :=
  fun h final out => ∃ compiled, translateBody r cfg opts tree path = .ok (.body compiled) ∧
    Runs δ h ((wrapLabels labels compiled).run r) final out

theorem Layout.translate (layout : Layout p tree test stmt) (ready : runtimeCoversReady tree = true)
    (legal : isLabelledFunction stmt = false) (inputs : Children r opts cfg path false p test stmt e s) :
    translateBody r cfg opts tree path = .ok (.body (loopBody (loopCode e.code s.code p) s.variables)) := by
  have flag : Tail.functionRoot cfg.strict tree = false := by
    cases layout <;> cases cfg.strict <;> rfl
  unfold translateBody
  rw [ready,flag]
  exact layout.compile legal inputs

theorem Layout.execution (layout : Layout p tree test stmt) (ready : runtimeCoversReady tree = true)
    (legal : isLabelledFunction stmt = false) (inputs : Children r opts cfg path false p test stmt e s) :
    SourceRuns δ r opts cfg tree path labels h final out ↔
      ∃ raw, Finishes δ r (e.eval r) (s.run r) labels p .undefined h final raw ∧
        out = raw.map (normalize labels) := by
  unfold SourceRuns
  rw [layout.translate ready legal inputs]
  refine Iff.trans ?_ (labelled_iff e.code s)
  constructor
  · rintro ⟨_,eq,ran⟩
    cases eq
    exact ran
  · exact fun ran => ⟨_,rfl,ran⟩

/-- Neither the child positions nor the cover guard need to be assumed
by a client with a fully refined source derivation. The early error is
checked before either child's translation is required. -/
theorem source (p : Phase) (d : ASI.RefinedText parser p.goal params text tree) :
    ∃ test stmt, Layout p tree test stmt ∧
      (isLabelledFunction stmt = true → ∀ r opts cfg path,
        translateBody r cfg opts tree path = .error .syntaxError) ∧
      (isLabelledFunction stmt = false → ∀ r opts cfg path e s,
        Children r opts cfg path false p test stmt e s → ∀ δ labels h final out,
        SourceRuns δ r opts cfg tree path labels h final out ↔
          ∃ raw, Finishes δ r (e.eval r) (s.run r) labels p .undefined h final raw ∧
            out = raw.map (normalize labels)) := by
  obtain ⟨test,stmt,layout⟩ := fromText p d
  refine ⟨test,stmt,layout,?_,?_⟩
  · intro bad r opts cfg path
    unfold translateBody
    rw [d.ready]
    exact layout.rejected bad
  · intro legal r opts cfg path e s inputs δ labels h final out
    exact layout.execution d.ready legal inputs

/-- After BreakableStatement and all immediately enclosing labels, a
residual jump can target only an outer construct. Empty completion
values cannot escape either loop algorithm. -/
inductive Exit (labels : List JSString) : Completion → Prop
  | normal (v) : Exit labels (.normal (some v))
  | thrown (v) : Exit labels (.throw v)
  | returned (v) : Exit labels (.returnValue v)
  | breakOutside (v l) (absent : l ∉ labels) : Exit labels (.breakLoop (some v) (some l))
  | continueOutside (v l) (absent : l ∉ labels) : Exit labels (.continueLoop (some v) (some l))

theorem Exit.filled (proof : Exit labels c) : ∃ v, c.value = some v := by
  cases proof <;> exact ⟨_,rfl⟩

private theorem normalized (stop : ¬Advances labels c) (prior : Value) :
    Exit labels (normalize labels (c.updateEmpty prior)) := by
  rcases c with _|x|x|⟨v,_|l⟩|⟨v,_|l⟩
  · exact False.elim (stop trivial)
  · exact .thrown _
  · exact .returned _
  · cases v <;> exact .normal _
  · by_cases mem : l ∈ labels
    · cases v <;> simp only [Completion.updateEmpty,normalize,ite_eq_left mem] <;> exact .normal _
    · cases v <;> simp only [Completion.updateEmpty,normalize,ite_eq_right mem] <;> exact .breakOutside _ _ mem
  · exact False.elim (stop trivial)
  · cases v <;> exact .continueOutside _ _ stop

theorem Finishes.classified (proof : Finishes δ r t body labels p prior h final (.ok c)) :
    Exit labels (normalize labels c) := by
  generalize eq : (Except.ok c : Outcome Completion) = answer at proof
  induction proof with
  | evalError | readError | bodyError => contradiction
  | done => cases eq;exact .normal _
  | exit _ stop => cases eq;exact normalized stop _
  | enter _ _ _ _ ih | advance _ _ _ ih => exact ih eq

theorem Layout.classified (layout : Layout p tree test stmt) (ready : runtimeCoversReady tree = true)
    (legal : isLabelledFunction stmt = false) (inputs : Children r opts cfg path false p test stmt e s)
    (ran : SourceRuns δ r opts cfg tree path labels h final (.ok c)) : Exit labels c := by
  obtain ⟨raw,proof,eq⟩ := (layout.execution ready legal inputs).mp ran
  cases raw with
  | error => cases eq
  | ok => cases eq; exact proof.classified

end Ecma262.Runtime.WhileAudit
