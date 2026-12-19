module

public import Ecma262.Runtime.DynamicEarlyAuditDecision
public import Ecma262.Runtime.DynamicCoverage.Constructors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode DynamicAudit DynamicCoverage
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- The parser runs to completion before the constructor's prototype
lookup. No heap change is introduced by a failed staged parse. -/
def Resume (δ : Dispatch) (h final : Heap) (out : Outcome β)
    (k : α → Program β) : Result α → Prop
  | .ok value => Runs δ h (k value) final out
  | .error issue => final = h ∧ outcome (Except.error issue : Result β) = some out

def Linked (p : Program β) (result : Result α) (k : α → Program β) : Prop :=
  ∀ {δ h final out}, Runs δ h p final out ↔ Resume δ h final out k result

private theorem link {x : Result α} {fn : α → Result β} {p : Program α}
    {k : α → Program γ} {next : β → Program γ}
    (left : Exact p x) (right : ∀ a, x = .ok a → Linked (k a) (fn a) next) :
    Linked (Program.bind p k) (Except.bind x fn) next := by
  intro δ h final out
  rw [Conventions.question_iff]
  unfold Exact at left
  cases x with
  | ok a =>
    have tail : Linked (k a) (fn a) next := right a rfl
    simp only [left,outcome,Option.some.injEq,Except.ok.injEq,reduceCtorEq,and_false,
      false_and,exists_false,or_false,Except.bind]
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,r⟩; exact tail.mp r
    · exact fun result => ⟨_,_,⟨rfl,rfl⟩,tail.mpr result⟩
  | error problem =>
    simp only [left,Except.bind,Resume,outcome]
    split <;> simp [eq_comm] <;> grind

variable {kind : DynamicKind} {params : List JSString} {text : JSString}
    {s : DynamicSource kind params text} {r : Realm} {opts : ScriptSyntax.Options}
    {ctor : ObjectId} {δ : Dispatch} {h final : Heap}

private theorem last {p b e : Node}
    (pass : checkTranslation (ScriptSyntax.translateBody r {annexB := r.browser} opts e) = .done ()) :
    Linked (finish kind r ctor s.full p b e opts)
      (if allPrivateIdentifiersValid e [] then .ok ⟨p,b,e⟩ else .error ⟨.expression,.privateNames⟩)
      (fun t : Trees => instantiate kind r ctor s.full t.params t.body) := by
  cases h : allPrivateIdentifiersValid e [] with
  | true =>
    cases kind <;> simp only [finish,generator,ite_true,Bool.false_eq_true,ite_false,h,pass]
    all_goals intro δ h final out; rfl
  | false =>
    cases kind <;> simp only [finish,generator,ite_true,Bool.false_eq_true,ite_false,h,pass]
    all_goals intro δ h final out; exact Exact.syntaxError .expression (issue := .privateNames) (by decide)

/-- The success result uses the first two trees. Translation of a valid
prefix cannot hide a later failure, even when the full expression is
invalid. This equivalence covers the checks performed on the actual
post-host path of all four constructors. -/
theorem linked (r : Realm) (ctor : ObjectId) (s : DynamicSource kind params text)
    (opts : ScriptSyntax.Options) (budget : Nat) :
    Linked (afterHook kind r ctor s.joined s.bodyParse s.full opts)
      (analyze (sourceFeatures r opts) s budget)
      (fun t => instantiate kind r ctor s.full t.params t.body) := by
  unfold afterHook analyze
  dsimp only [Bind.bind]
  apply link (read_exact (goal := .FormalParameters) .parameters rfl rfl budget)
  intro p readP
  apply link (inspect_exact _ _)
  intro _ checkP
  obtain ⟨ps,translatedP⟩ := parameterPieceOf (r := r) (opts := opts) (goal readP).1 (inspected checkP)
  rw [translatedP]
  dsimp only [checkTranslation,Program.bind,Program.done]
  apply link (read_exact (goal := kind.bodyGoal) .body (by cases kind <;> rfl)
    (by cases kind <;> rfl) budget)
  intro b readB
  unfold afterBody
  dsimp only [Bind.bind]
  apply link (inspect_exact _ _)
  intro _ checkB
  obtain ⟨labels,code,translatedB,_⟩ := bodyPieceOf (kind := kind) (r := r) (opts := opts)
    (goal readB).1 (inspected checkB)
  simp only [labels,translatedB,ite_true,ite_self]
  dsimp only [checkTranslation,Program.bind,Program.done]
  apply link (read_exact (goal := kind.expressionGoal) .expression (by cases kind <;> rfl)
    (by cases kind <;> rfl) budget)
  intro e readE
  apply link (inspect_exact _ _)
  intro _ checkE
  obtain ⟨expr,translatedE⟩ := expressionPieceOf (kind := kind) (r := r) (opts := opts)
    (goal readE).1 (inspected checkE)
  apply last
  rw [translatedE]; rfl

end Ecma262.Runtime.DynamicEarlyAudit
