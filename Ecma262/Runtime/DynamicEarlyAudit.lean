module

public import Ecma262.Runtime.DynamicEarlyAuditDispatch
public import Ecma262.Runtime.DynamicEarlyAuditThree

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode DynamicAudit ScriptSyntax

variable {kind : DynamicKind} {texts : List JSString} {body : JSString}
    {s : DynamicSource kind texts body} {r : Realm} {opts : Options}
    {ctor : ObjectId} {nt : Option ObjectId} {δ : Dispatch} {h mid final : Heap}
    {budget : Nat} {f : Features}

theorem accepted_iff :
    analyze f s budget = .ok t ↔ DynamicAccepted f s t.params t.body t.expr := by
  cases t
  exact ⟨fun ok => accepted ok,fun ok => pass ok _⟩

theorem rejected (err : analyze f s budget = .error why) :
    ¬∃ p b e, DynamicAccepted f s p b e := by
  rintro ⟨p,b,e,ok⟩
  rw [pass ok budget] at err
  contradiction

private theorem literal_stable (annex : Bool) (n : Node) (a b : Nat) :
    SourceDecision.literal annex a n = SourceDecision.literal annex b n := by
  have good := (SourceDecision.literal_iff annex a n).1.trans
    (SourceDecision.literal_iff annex b n).1.symm
  have bad := (SourceDecision.literal_iff annex a n).2.trans
    (SourceDecision.literal_iff annex b n).2.symm
  cases x : SourceDecision.literal annex a n with
  | none =>
    cases y : SourceDecision.literal annex b n with
    | none => rfl
    | some v => cases v <;> grind
  | some v => cases v <;> grind

private theorem read_stable {goal : NT} (stage : Stage) (cfg : Config) (args : List Argument)
    (syn : LexicalAudit.syntactic goal)
    (inner : SourceAgreement.Localization.Reachable.external goal = false)
    (input : JSString) (a b : Nat) :
    read stage cfg goal args syn input a = read stage cfg goal args syn input b := by
  have regex : ∀ xs, patterns stage cfg.annexB a xs = patterns stage cfg.annexB b xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons n xs ih => simp only [patterns,literal_stable _ _ a b,ih]
  unfold read
  rw [SourceAgreement.Internal.fuel SourceAgreement.fixed syn inner a b]
  split
  · rfl
  · rw [regex]

/-- Varying the fast-path budget does not change a tree, the reported
stage of failure, or the distinction between rejection and a gap. -/
theorem stable (a b : Nat) : analyze f s a = analyze f s b := by
  have params := read_stable (goal := .FormalParameters) .parameters (dynamicParseConfig f)
    kind.parameterFlags rfl rfl s.joined a b
  have code := read_stable (goal := kind.bodyGoal) .body (dynamicParseConfig f)
    kind.bodyFlags (by cases kind <;> rfl) (by cases kind <;> rfl) s.bodyParse a b
  have expr := read_stable (goal := kind.expressionGoal) .expression (dynamicParseConfig f)
    [] (by cases kind <;> rfl) (by cases kind <;> rfl) s.full a b
  unfold analyze
  simp only [params,code,expr]

/-- A syntax failure at a particular stage gives a real abrupt
constructor run. The last state is the host's approval state. -/
theorem syntax_error {h₁ : Heap} {values : List Value}
    (conv : Converted δ r h values.dropLast h₁ texts)
    (toBody : Runs δ h₁ (dynamicString r (values.getLast?.getD (.string JSString.empty))) mid (.ok body))
    (allowed : Runs δ mid (δ.host.ensureCompile
      (request r values.dropLast (values.getLast?.getD (.string JSString.empty)) s)) final (.ok ()))
    (err : analyze (sourceFeatures r opts) s budget = .error why)
    (valid : why.issue ≠ .unavailable) :
    Runs δ h (constructor kind r ctor nt values opts) final (.error (.fault .syntaxError)) := by
  rw [show constructor kind r ctor nt values opts =
      create kind r ctor nt values.dropLast (values.getLast?.getD (.string JSString.empty)) opts from
      by cases kind <;> rfl]
  apply approved conv toBody allowed
  apply (linked r _ s opts budget).mpr
  simp [err,Resume,outcome,valid]

theorem unavailable {out : Outcome ObjectId}
    (err : analyze (sourceFeatures r opts) s budget = .error ⟨stage,.unavailable⟩) :
    ¬Runs δ h (afterHook kind r ctor s.joined s.bodyParse s.full opts) final out := by
  intro run
  have fail := (linked r _ s opts budget).mp run
  simp [err,Resume,outcome] at fail

/-- Successful public constructor calls can be checked with a single
executable analysis of the three strings. The function factory receives
the independent parameter and body trees, including their source spans. -/
theorem constructor_iff (budget : Nat) :
    Runs δ h (constructor kind r ctor nt values opts) final (.ok fn) ↔
    ∃ params text, ∃ source : DynamicSource kind params text, ∃ before after ready t,
      Converted δ r h values.dropLast before params ∧
      Runs δ before (dynamicString r (values.getLast?.getD (.string JSString.empty))) after (.ok text) ∧
      Runs δ after (δ.host.ensureCompile (request r values.dropLast
        (values.getLast?.getD (.string JSString.empty)) source)) ready (.ok ()) ∧
      analyze (sourceFeatures r opts) source budget = .ok t ∧
      Runs δ ready (instantiate kind r (nt.getD ctor) source.full t.params t.body) final (.ok fn) := by
  rw [DynamicCoverage.constructor_iff]
  constructor
  · rintro ⟨xs,body,src,h₁,h₂,h₃,p,b,e,one,two,three,ok,made⟩
    exact ⟨xs,body,src,h₁,h₂,h₃,⟨p,b,e⟩,one,two,three,pass ok _,made⟩
  · rintro ⟨xs,body,src,h₁,h₂,h₃,t,one,two,three,ok,made⟩
    exact ⟨xs,body,src,h₁,h₂,h₃,_,_,_,one,two,three,accepted ok,made⟩

theorem exprSyn (k : DynamicKind) : LexicalAudit.syntactic k.expressionGoal := by
  cases k <;> rfl

/-- The enclosing expression is a separate grammatical question.
This test can pass even when the parameter parse has failed. -/
def whole (f : Features) (s : DynamicSource kind texts body) (budget := 200000) : Bool :=
  match read .expression (dynamicParseConfig f) kind.expressionGoal []
    (exprSyn kind) s.full budget with
  | .error _ => false
  | .ok e => (checkTree (dynamicParseConfig f) f e).isOk && allPrivateIdentifiersValid e []

def Whole (f : Features) (s : DynamicSource kind texts body) (e : Node) : Prop :=
  ASI.RefinedText (dynamicParseConfig f) kind.expressionGoal [] (UTF16.stringToCodePoints s.full) e ∧
    checkTree (dynamicParseConfig f) f e = .ok () ∧
    ValidExpressions (dynamicParseConfig f) f.callTargets false e ∧
    allPrivateIdentifiersValid e [] = true

theorem whole_iff : whole f s budget = true ↔ ∃ e, Whole f s e := by
  unfold whole
  constructor
  · intro yes
    split at yes <;> try contradiction
    rename_i e found
    obtain ⟨parse,patterns⟩ := goal found
    obtain ⟨pass,privateNames⟩ := Bool.and_eq_true_iff.mp yes
    have check : checkTree (dynamicParseConfig f) f e = .ok () := by
      cases eq : checkTree (dynamicParseConfig f) f e with
      | error err => rw [eq] at pass; contradiction
      | ok u => cases u; rfl
    exact ⟨e,parse,check,Success.expressions parse patterns check,privateNames⟩
  · rintro ⟨e,parse,check,valid,privateNames⟩
    rw [fromParse (syn := exprSyn kind) (by cases kind <;> rfl) parse valid rfl]
    simp [check,privateNames,Except.isOk,Except.toBool]

end Ecma262.Runtime.DynamicEarlyAudit
