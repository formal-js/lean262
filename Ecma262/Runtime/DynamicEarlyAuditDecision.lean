module

public import Ecma262.Runtime.DynamicEarlyAuditGoal
public import Ecma262.Runtime.DynamicAudit.Success

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Trees where
  params : Node
  body : Node
  expr : Node

def inspect (stage : Stage) : ModuleResult Unit → Result Unit
  | .ok () => .ok ()
  | .error .syntaxError => .error ⟨stage,.early⟩
  | .error _ => .error ⟨stage,.unavailable⟩

theorem inspect_exact (stage : Stage) (check : ModuleResult Unit) :
    Exact (checkSourceResult check) (inspect stage check) := by
  cases check with
  | ok u => cases u; exact Exact.done ()
  | error err => cases err with
    | syntaxError => exact Exact.syntaxError stage (issue := .early) (by decide)
    | invalidTree nt => exact Exact.outside stage nt
    | stringLimit => exact Exact.outside stage none

variable {kind : DynamicKind} {params : List JSString} {text : JSString}
    {f : Features} {budget : Nat}
    {p b e : Node}

/-- The first and second parses see only their own strings. The
third parse can reject a pair of fragments that pass in isolation. -/
def analyze (f : Features) (source : DynamicSource kind params text)
    (budget := 200000) : Result Trees := do
  let c := dynamicParseConfig f
  let p ← read .parameters c .FormalParameters kind.parameterFlags rfl source.joined budget
  inspect .parameters (checkParameterFragment f p)
  let b ← read .body c kind.bodyGoal kind.bodyFlags (by cases kind <;> rfl) source.bodyParse budget
  inspect .body (checkTree (dynamicConfig f b) f b)
  let e ← read .expression c kind.expressionGoal [] (by cases kind <;> rfl) source.full budget
  inspect .expression (checkTree c f e)
  unless allPrivateIdentifiersValid e [] do throw ⟨.expression,.privateNames⟩
  return ⟨p,b,e⟩

def erase : Result α → Result Unit
  | .ok _ => .ok ()
  | .error err => .error err

private theorem sequence {x : Result α} {fn : α → Result β} {p : Program α} {k : α → Program Unit}
    (left : Exact p x) (right : ∀ a, Exact (k a) (erase (fn a))) :
    Exact (Program.bind p k) (erase (Except.bind x fn)) := by
  rw [show erase (Except.bind x fn) = Except.bind x (fun a => erase (fn a)) by cases x <;> rfl]
  exact Exact.bind left (fun a _ => right a)

/-- Relates success, syntax errors and absence of a derivation to the
actual conformance-site program, not just its success predicate. -/
theorem exact_check (f : Features) (s : DynamicSource kind params text) (budget : Nat) :
    Exact (Conformance.checkDynamic f s) (erase (analyze f s budget)) := by
  unfold Conformance.checkDynamic analyze
  dsimp only [Bind.bind]
  apply sequence (read_exact (goal := .FormalParameters) .parameters rfl rfl budget)
  intro p
  apply sequence (inspect_exact _ _)
  intro x
  apply sequence (read_exact (goal := kind.bodyGoal) .body (by cases kind <;> rfl) (by cases kind <;> rfl) budget)
  intro b
  apply sequence (inspect_exact _ _)
  intro y
  apply sequence (read_exact (goal := kind.expressionGoal) .expression (by cases kind <;> rfl) (by cases kind <;> rfl) budget)
  intro e
  apply sequence (inspect_exact _ _)
  intro v
  split
  · exact Exact.done ()
  · exact Exact.syntaxError .expression (issue := .privateNames) (by decide)

theorem inspected {s : Stage} {m : ModuleResult Unit} (passed : inspect s m = .ok u) :
    m = .ok () := by
  cases m with
  | ok u => cases u; rfl
  | error err => cases err <;> cases passed

private theorem split_ok {x : Result α} {fn : α → Result β} {v : β}
    (ok : Except.bind x fn = .ok v) :
    ∃ a, x = .ok a ∧ fn a = .ok v := by
  cases x with
  | ok a => exact ⟨a,rfl,ok⟩
  | error => contradiction

theorem goal {stage : Stage} {c : Config} {goal : NT} {args : List Argument}
    {syn : LexicalAudit.syntactic goal} {s : JSString} {t : Node}
    (pass : read stage c goal args syn s budget = .ok t) :
    ASI.RefinedText c goal args (UTF16.stringToCodePoints s) t ∧ SourceSuccess.patterns c.annexB t := by
  unfold read at pass
  cases eq : Chart.totalReadSource c goal args syn (UTF16.stringToCodePoints s) budget <;>
    rw [eq] at pass <;> try contradiction
  rename_i tree parsed
  obtain ⟨_,valid,same⟩ := split_ok pass
  cases Except.ok.inj same
  refine ⟨parsed,SourceSuccess.pattern_coverage ?_⟩
  intro l mem
  have good : ∀ xs u, patterns stage c.annexB budget xs = .ok u →
      l ∈ xs → RegExp.isValidRegularExpressionLiteral c.annexB l := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro u ok found
      rw [patterns] at ok
      split at ok <;> try contradiction
      rcases List.mem_cons.mp found with rfl|later
      · exact (SourceDecision.literal_iff _ budget _).1.mp (by assumption)
      · exact ih _ ok later
  exact good _ _ valid (mem_literalOrder.mpr mem)

variable {s : DynamicSource kind params text}

theorem accepted (ok : analyze f s budget = .ok t) :
    DynamicAccepted f s t.params t.body t.expr := by
  unfold analyze at ok
  dsimp only [Bind.bind] at ok
  obtain ⟨p,readP,rest⟩ := split_ok ok
  obtain ⟨_,validP,rest⟩ := split_ok rest
  obtain ⟨b,readB,rest⟩ := split_ok rest
  obtain ⟨_,validB,rest⟩ := split_ok rest
  have standalone := inspected validP
  have body := inspected validB
  have parameter := (AnnexC.sequence_ok _ _ |>.mp standalone).1
  obtain ⟨parseP,patP⟩ := goal readP
  obtain ⟨parseB,patB⟩ := goal readB
  obtain ⟨e,readE,rest⟩ := split_ok rest
  obtain ⟨_,validE,rest⟩ := split_ok rest
  have expression := inspected validE
  obtain ⟨parseE,patE⟩ := goal readE
  split at rest <;> try contradiction
  cases Except.ok.inj rest
  exact ⟨parseP,parseB,parseE,standalone,body,expression,
    DynamicAudit.Success.expressions parseP patP parameter,
    DynamicAudit.Success.expressions parseB patB body,
    DynamicAudit.Success.expressions parseE patE expression,by assumption⟩

theorem unique (a : DynamicAccepted f s p b e) (d : DynamicAccepted f s p' b' e') :
    p = p' ∧ b = b' ∧ e = e' := by
  refine ⟨SourceAgreement.unique_internal rfl rfl a.parameterParse d.parameterParse,?_,?_⟩
  · exact SourceAgreement.unique_internal (goal := kind.bodyGoal) (by cases kind <;> rfl)
      (by cases kind <;> rfl) a.bodyParse d.bodyParse
  · exact SourceAgreement.unique_internal (goal := kind.expressionGoal) (by cases kind <;> rfl)
      (by cases kind <;> rfl) a.expressionParse d.expressionParse

theorem fromParse {stage : Stage} {web : Bool} {c : Config} {goal : NT} {args : List Argument}
    {syn : LexicalAudit.syntactic goal} {t : Node} {input : JSString} {mode : Config}
    (inner : SourceAgreement.Localization.Reachable.external goal = false)
    (parse : ASI.RefinedText c goal args (UTF16.stringToCodePoints input) t)
    (pats : ValidExpressions mode web false t) (legacy : mode.annexB = c.annexB) :
    read stage c goal args syn input budget = .ok t := by
  unfold read
  cases Chart.totalReadSource c goal args syn (UTF16.stringToCodePoints input) budget with
  | no bad => exact (bad _ parse).elim
  | yes x good =>
    cases SourceAgreement.unique_internal syn inner parse good
    have check : ∀ xs, (∀ l ∈ xs, RegExp.isValidRegularExpressionLiteral c.annexB l) →
        patterns stage c.annexB budget xs = .ok () := by
      intro xs
      induction xs with
      | nil => exact fun _ => rfl
      | cons l xs ih =>
        intro all
        rw [patterns,(SourceDecision.literal_iff ..).1.mpr (all l (.head _))]
        exact ih (fun x m => all x (.tail _ m))
    have goodPats : SourceSuccess.patterns c.annexB t := by rw [← legacy]; exact pats.2
    have eq := check (literalOrder (Conformance.regularExpressions t))
      (fun l m => SourceRejection.patterns_checked goodPats l (mem_literalOrder.mp m))
    simp only [eq,Except.bind]

theorem pass (ok : DynamicAccepted f s p b e) (budget : Nat) :
    analyze f s budget = .ok ⟨p,b,e⟩ := by
  unfold analyze
  dsimp only [Bind.bind]
  rw [fromParse (syn := rfl) rfl ok.parameterParse ok.parametersPatterns rfl]
  dsimp only [Except.bind]
  rw [ok.standaloneParametersValid]
  dsimp only [inspect,Except.bind]
  rw [fromParse (syn := by cases kind <;> rfl) (by cases kind <;> rfl) ok.bodyParse ok.bodyPatterns rfl]
  dsimp only [Except.bind]
  rw [ok.bodyValid]
  dsimp only [inspect,Except.bind]
  rw [fromParse (syn := by cases kind <;> rfl) (by cases kind <;> rfl)
    ok.expressionParse ok.expressionPatterns rfl]
  dsimp only [Except.bind]
  rw [ok.expressionValid,ok.privateNames]
  rfl

end Ecma262.Runtime.DynamicEarlyAudit
