module

public import Ecma262.Runtime.SwitchAudit.Assembly
public import Ecma262.Runtime.SwitchAudit.Binding

@[expose] public section

/-!
SwitchStatement (pinned draft lines 23178–23355). The generated rules
supply every case and default in source order. The only subcompilations
supplied via Checked are for the expressions and statement lists. Local
statement and block checks are still required, including the optional
legacy-function rule. Execution is relational over arbitrary heaps.
-/

namespace Ecma262.Runtime.SwitchAudit
open Grammar ScriptSyntax ReferenceRecords
open LoopAudit (nested normalize run_nested)

variable {δ : Dispatch} {r : Realm} {e : IR.Exp} {leg : Bool}
    {h final : Heap} {out : Outcome Completion} {source : Config}
    {i : Inputs} {path : Path}

def labels (names : List JSString) (s : ScriptBody) :=
  names.foldr (fun name body => body.withLabel name) s

def asLabelled (s : ScriptBody) (r : Realm) : Labelled := (s.labelledRun.getD (.plain s.code)).denote r

theorem switch_labels (p : Plan) (names : List JSString) :
    asLabelled (labels names (p.statement e leg)) r =
      nested names (fun _ => switchStatement r (e.denote r) p.decls (p.block r) leg) := by
  induction names with
  | nil => rfl
  | cons name names ih =>
    change labelled name (asLabelled (labels names _) r) = _
    rw [ih]
    rfl

theorem labelled_run (p : Plan) (names : List JSString) :
    (labels names (p.statement e leg)).run r =
      nested names (fun _ => switchStatement r (e.denote r) p.decls (p.block r) leg) [] := by
  rw [← switch_labels]
  cases names <;> rfl

/-- The covering BreakableStatement consumes an unlabelled break. Each
surrounding label catches only a break naming that label. Continue
targets always propagate, even if a target name appears in the list. -/
theorem labelled_execution (p : Plan) (names : List JSString) :
    Runs δ h ((labels names (p.statement e leg)).run r) final out ↔
      ∃ answer, switching δ r (e.denote r) p.decls (p.block r) leg h final answer ∧
        out = answer.map (normalize names) := by
  rw [labelled_run]
  change run δ _ _ _ _ ↔ _
  rw [run_nested,run_switch]
  constructor
  · rintro (⟨_,_,ran,rfl,rfl⟩|⟨_,err,rfl⟩)
    · exact ⟨_,ran,rfl⟩
    · exact ⟨_,err,rfl⟩
  rintro ⟨(_|_),step,rfl⟩
  · exact .inr ⟨_,step,rfl⟩
  exact .inl ⟨_,_,step,rfl,rfl⟩

theorem labelled_filled (p : Plan) (names : List JSString)
    (ran : Runs δ h ((labels names (p.statement e leg)).run r) final (.ok c)) :
    ∃ v, c.value = some v := by
  obtain ⟨(_|answer),ok,eq⟩ := (labelled_execution p names).mp ran
  · contradiction
  cases eq
  obtain ⟨v,hv⟩ := filled_switch _ _ _ _ _ _ _ ok
  rcases answer with _|_|_|⟨_,_|target⟩|_
  all_goals try exact ⟨v,hv⟩
  · exact ⟨_,rfl⟩
  · unfold normalize; split <;> exact ⟨v,hv⟩

/-- End to end from the actual grammar derivation through the Script
compiler to execution. A single plan supplies declarations for the
whole switch and the split between the two selector searches. -/
theorem compiled_execution (d : Parse source .SwitchStatement args tokens)
    (ready : Checked i (root d) path) (names : List JSString) :
    (∃ body, LoopAudit.compile i.realm i.options (root d) path i.cfg i.tail = .ok (.body body) ∧
      Runs δ h ((labels names body).run i.realm) final out) ↔
    let p := i.plan (root d) path
    let leg := legacy i.realm i.cfg
    p.valid leg ∧ ∃ answer,
      switching δ i.realm ((i.expr (2::path)).eval i.realm) p.decls (p.block i.realm) leg h final answer ∧
      out = answer.map (normalize names) := by
  rw [translated d ready]
  dsimp only [Plan.check]
  split
  next good => simp only [Except.ok.injEq,Piece.body.injEq,exists_eq_left',good,true_and,labelled_execution,
    IR.Expr.denote_code]
  next bad => simp [bad]

/-- The public body translator also checks that all required covers
have been refined, and sets the initial tail-position flag. -/
theorem translated_execution (d : Parse source .SwitchStatement args tokens)
    (ready : Checked i (root d) path) (tail : i.tail = Tail.functionRoot i.cfg.strict (root d))
    (names : List JSString) :
    (∃ body, translateBody i.realm i.cfg i.options (root d) path = .ok (.body body) ∧
      Runs δ h ((labels names body).run i.realm) final out) ↔
    let p := i.plan (root d) path
    let leg := legacy i.realm i.cfg
    runtimeCoversReady (root d) ∧ p.valid leg ∧ ∃ answer,
      switching δ i.realm ((i.expr (2::path)).eval i.realm) p.decls (p.block i.realm) leg h final answer ∧
      out = answer.map (normalize names) := by
  cases covers : runtimeCoversReady (root d)
  · simp [translateBody,covers]
  simp only [translateBody,covers,Bool.not_true,Bool.false_eq_true,ite_false,true_and,← tail]
  exact compiled_execution d ready names

end Ecma262.Runtime.SwitchAudit
