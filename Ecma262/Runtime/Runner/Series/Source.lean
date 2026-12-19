module

public import Ecma262.Runtime.GlobalAudit.Evaluation
public import Ecma262.Runtime.Runner.Series.Negative
public import Ecma262.Runtime.SourceSuccess

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Series
open Grammar Grammar.SourceCode Conformance

variable {δ : Dispatch} {h f : Heap} {r : Realm} {text : SourceText} {out : Completion}

/-- Successful parsing of a separate Script, the fresh Script Record,
and execution of precisely the translated body stored in that record. -/
def Evaluated (δ : Dispatch) (r : Realm) (h : Heap) (text : SourceText)
    (f : Heap) (out : Completion) : Prop :=
  ∃ id tree body parsed,
    Runs δ h (parseScript r text) parsed (.ok (.ok id)) ∧
    Accepted .script (sourceFeatures r {}) text.pointsOf tree ∧
    h.scripts id = none ∧ parsed.scripts id = some ⟨r,tree,none⟩ ∧
    ScriptSyntax.translatedScript r {} {annexB := r.browser} tree = .ok body ∧
    Runs δ parsed (scriptEvaluation r id (body.denote r)) f (.ok out)

theorem evaluated_iff :
    Runs δ h (script r text) f (.ok (.ok out)) ↔ Evaluated δ r h text f out := by
  constructor
  · intro run
    obtain ⟨parsed,answer,read,rest⟩ := Series.split run
    cases answer with
    | error => cases rest
    | ok id =>
      obtain ⟨_,_,eval,done⟩ := Series.split rest
      cases done
      obtain ⟨_,tree,syntaxRun,store⟩ := Series.split (SourceSuccess.reported read)
      obtain ⟨rfl,ok,body,translated⟩ := SourceSuccess.script_code_translation syntaxRun
      obtain ⟨unused,stored⟩ := SourceSuccess.issued store
      refine ⟨id,tree,body,parsed,read,ok,unused,stored,translated,?_⟩
      have ev := (GlobalAudit.evaluated (opts := {}) stored translated).mp eval
      rw [← GlobalAudit.run_script] at ev
      exact ev
  · rintro ⟨id,tree,body,parsed,read,_,_,stored,translated,run⟩
    refine read.bind_normal ?_
    have evaluated : Runs δ parsed (evaluateScriptRecord id) f (.ok out) := by
      apply (GlobalAudit.evaluated (opts := {}) stored translated).mpr
      rw [← GlobalAudit.run_script]
      exact run
    exact evaluated.bind_normal .done

private def Kept (start after : Heap) : {α : Type} → Command α → Prop
  | _, .newScript _ => after.contexts = start.contexts
  | _, _ => True

private theorem kept {cmd : Command α} {result : Outcome α}
    (op : Executes δ h cmd f result) : Kept h f cmd := by
  cases op <;> first | exact True.intro | rfl

/-- Parsing a fresh record and running the body restore the caller's
stack even when the Script throws. -/
theorem Evaluated.restores (ev : Evaluated δ r h text f out) : f.contexts = h.contexts := by
  obtain ⟨id,tree,body,parsed,read,_,_,_,_,run⟩ := ev
  rw [GlobalAudit.caller run]
  obtain ⟨_,_,syntaxRun,store⟩ := Series.split (SourceSuccess.reported read)
  obtain ⟨rfl,_⟩ := SourceSuccess.script_code syntaxRun
  cases store with
  | step cmd tail =>
    cases tail
    exact kept cmd

inductive EvaluatedList (δ : Dispatch) (r : Realm) : Heap → List SourceText → Heap → Prop where
  | nil : EvaluatedList δ r start [] start
  | cons : Evaluated δ r start src mid (.normal v) →
      EvaluatedList δ r mid rest final → EvaluatedList δ r start (src :: rest) final

theorem list_iff : NormalScripts δ r h libs f ↔ EvaluatedList δ r h libs f := by
  constructor
  · intro scripts
    induction scripts with
    | nil => exact .nil
    | cons one _ ih => exact .cons (evaluated_iff.mp one) ih
  · intro scripts
    induction scripts with
    | nil => exact .nil
    | cons one _ ih => exact .cons (evaluated_iff.mpr one) ih

theorem EvaluatedList.restores (ev : EvaluatedList δ r h libs f) : f.contexts = h.contexts := by
  induction ev with
  | nil => rfl
  | cons one _ ih => exact ih.trans one.restores

variable {p : RealmLayout.Policies} {libs : List SourceText} {setup : Setup p libs}
    {fuel : Nat} {ready : Heap}

theorem prepared (recorded : Returned setup ready (.ok true)) :
    let r := RealmLayout.realm p
    let δ := dispatch r (isolatedHost p.agentSignifier p.agentCanSuspend)
    ∃ initial, Runs δ empty (initializeHostDefinedRealm r) initial (.ok ()) ∧
      EvaluatedList δ r initial libs ready := by
  obtain ⟨_,run,_⟩ := recorded
  obtain ⟨initial,_,init,loaded⟩ := Series.split run
  exact ⟨_,init,list_iff.mp (load_iff.mp loaded)⟩

theorem positive (ok : classify (run p libs setup text fuel) = .normal) :
    let r := RealmLayout.realm p
    let δ := dispatch r (isolatedHost p.agentSignifier p.agentCanSuspend)
    ∃ initial ready final v,
      Runs δ empty (initializeHostDefinedRealm r) initial (.ok ()) ∧
      EvaluatedList δ r initial libs ready ∧
      Evaluated δ r ready text final (.normal v) ∧
      final.contexts = initial.contexts ∧ synchronous final = true := by
  obtain ⟨_,_,_,saved,idle,ran⟩ := snapshot ok
  obtain ⟨initial,init,loaded⟩ := prepared saved
  have ev := evaluated_iff.mp ran
  exact ⟨_,_,_,_,init,loaded,ev,ev.restores.trans loaded.restores,idle⟩

theorem negative (ok : Negative.classify (Negative.run p libs setup text expected fuel) = .matched) :
    let r := RealmLayout.realm p
    let δ := dispatch r (isolatedHost p.agentSignifier p.agentCanSuspend)
    ∃ initial ready thrown mid final err ctor,
      Runs δ empty (initializeHostDefinedRealm r) initial (.ok ()) ∧
      EvaluatedList δ r initial libs ready ∧
      Evaluated δ r ready text thrown (.throw (.object err)) ∧
      thrown.contexts = initial.contexts ∧
      Runs δ thrown (get err (key "constructor")) mid (.ok (.object ctor)) ∧
      Runs δ mid (get ctor (key "name")) final (.ok (.string expected)) ∧
      synchronous final = true := by
  obtain ⟨_,_,_,_,_,_,saved,ran,read,name,idle,_⟩ := Negative.match_sound ok
  obtain ⟨initial,init,loaded⟩ := prepared saved
  have ev := evaluated_iff.mp ran
  exact ⟨_,_,_,_,_,_,_,init,loaded,ev,ev.restores.trans loaded.restores,read,name,idle⟩

end Ecma262.Runtime.Runner.Series
