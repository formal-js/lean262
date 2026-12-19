module

public import Ecma262.Runtime.StatementAudit.Script
public import Ecma262.Runtime.SourceSuccess

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax LoopAudit Syntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-- Each leaf compiles to its actual statement, with exactly the path
and tail-position flag determined by the grammar above it. -/
inductive Compiled (r : Realm) (opts : Options) (cfg : Config) :
    List Site → List ScriptBody → Prop where
  | nil : Compiled r opts cfg [] []
  | cons (first : compile r opts site.tree site.path cfg site.tail = .ok (.body part))
      (more : Compiled r opts cfg rest parts) :
      Compiled r opts cfg (site :: rest) (part :: parts)

theorem decode_iff {p : Translation Piece} :
    decode p = .ok s ↔ p = .ok (.body s) := by
  cases p with
  | error => simp [decode]
  | ok piece => cases piece <;> simp [decode]

theorem compiled_iff {sites : List Site} {parts : List ScriptBody} :
    sites.mapM (read r opts cfg) = .ok parts ↔ Compiled r opts cfg sites parts := by
  induction sites generalizing parts with
  | nil =>
    constructor
    · intro eq; cases eq; exact .nil
    · intro h; cases h; rfl
  | cons site rest ih =>
    rw [List.mapM_cons]
    constructor
    · cases front : read r opts cfg site with
      | error => intro eq; cases eq
      | ok b =>
        cases back : rest.mapM (read r opts cfg) with
        | error => intro eq; cases eq
        | ok bs =>
          intro eq; cases eq
          exact .cons (decode_iff.mp front) (ih.mp back)
    · intro ok
      cases ok with
      | cons item more =>
        rw [ih.mpr more,show read r opts cfg site = _ from decode_iff.mpr item]
        rfl

inductive Assembly (c : Config) (r : Realm) (opts : Options) : Node → ScriptBody → List ScriptBody → Prop where
  | empty (nil : n.children = []) :
      Assembly c r opts n {code := .done (.normal (some .undefined))} []
  | body (order : Order c x [0,0] false sites)
      (partsOk : Compiled r opts (config r c (tree ts us ρ σ x)) sites parts)
      (noUsing : StatementErrors.containsUsing x = false)
      (labels : validLabelsFor (config r c (tree ts us ρ σ x)) (tree ts us ρ σ x) = true)
      (valid : invalid (tree ts us ρ σ x) (ScriptBody.list parts) = false)
      (legacy : withLegacySites (config r c (tree ts us ρ σ x)) opts (tree ts us ρ σ x)
          [] (ScriptBody.list parts) = .ok {ScriptBody.list parts with legacySites := extra}) :
      Assembly c r opts (tree ts us ρ σ x) {ScriptBody.list parts with legacySites := extra} parts

private theorem legacy_shape {result : ScriptBody} (good : withLegacySites cfg opts n [] s = .ok result) :
    ∃ extra, result = {s with legacySites := extra} := by
  unfold withLegacySites at good
  split at good
  · cases good; exact ⟨s.legacySites,rfl⟩
  · split at good
    · contradiction
    · cases good; exact ⟨_,rfl⟩

theorem assembled (parse : ASI.RefinedText c .Script [] src n)
    (translated : translatedScript r opts c n = .ok s) : ∃ parts, Assembly c r opts n s parts := by
  rcases from_text parse r opts with ⟨nil,empty⟩|⟨ts,us,ρ,σ,x,sites,rfl,order,actual⟩
  · rw [empty] at translated
    cases translated; exact ⟨[],.empty nil⟩
  rw [actual] at translated
  simp only [finishScript,content] at translated
  split at translated
  · rename_i labels
    split at translated
    · cases translated
    · rename_i noUsing
      unfold top at translated
      cases mapped : sites.mapM (read r opts (config r c (tree ts us ρ σ x))) with
      | error => rw [mapped] at translated; cases translated
      | ok parts =>
        rw [mapped] at translated
        simp only [Except.map,Bind.bind,Except.bind] at translated
        split at translated
        · cases translated
        · rename_i valid
          obtain ⟨extra,rfl⟩ := legacy_shape translated
          exact ⟨_,.body order (compiled_iff.mp mapped) (Bool.eq_false_iff.mpr noUsing) labels
            (Bool.eq_false_iff.mpr valid) translated⟩
  · contradiction

theorem parsed {δ : Dispatch} {h stored : Heap} {r : Realm}
    (ok : Runs δ h (parseScript r text host opts) stored (.ok (.ok i))) :
    ∃ n s, SourceCode.Accepted .script (sourceFeatures r opts) text.pointsOf n ∧
      h.scripts i = none ∧ stored.scripts i = some ⟨r,n,host⟩ ∧
      translatedScript r opts {annexB := r.browser} n = .ok s ∧
      ∃ parts, Assembly {annexB := r.browser} r opts n s parts := by
  unfold parseScript at ok
  obtain ⟨_,n,read,store⟩ := SourceSuccess.bind_ok (SourceSuccess.reported ok)
  obtain ⟨rfl,accepted,s,compiled⟩ := SourceSuccess.script_code_translation read
  obtain ⟨unused,found⟩ := SourceSuccess.issued store
  exact ⟨n,s,accepted,unused,found,compiled,assembled accepted.parsed compiled⟩

end Ecma262.Runtime.StatementAudit
