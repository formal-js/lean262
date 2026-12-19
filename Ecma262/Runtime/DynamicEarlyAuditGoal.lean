module

public import Ecma262.Grammar.DynamicEarlyAudit
public import Ecma262.Runtime.SourceAgreement.Theorem
public import Ecma262.Runtime.SourceDecision.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode SourceAgreement
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Stage where
  | parameters | body | expression
  deriving DecidableEq, Repr

inductive Issue where
  | grammar | regexp | early | privateNames | unavailable
  deriving DecidableEq, Repr

structure Diagnostic where
  stage : Stage
  issue : Issue
  deriving DecidableEq, Repr

abbrev Result := Except Diagnostic

/-- An input outside an operation's domain has no outcome. A concrete
syntax error instead gives a derivation of the abrupt completion. -/
def outcome : Result α → Option (Outcome α)
  | .ok x => some (.ok x)
  | .error why => if why.issue == .unavailable then none else some (.error (.fault .syntaxError))

def Exact (p : Program α) (answer : Result α) : Prop :=
  ∀ {δ h final out}, Runs δ h p final out ↔ final = h ∧ outcome answer = some out

namespace Exact

variable {p : Program α} {k : α → Program β} {x : Result α} {f : α → Result β}

theorem done (x : α) : Exact (.done x) (.ok x) := by
  intro δ h final out
  constructor
  · intro r; cases r; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,eq⟩; cases Option.some.inj eq; exact .done

theorem syntaxError (stage : Stage) (bad : issue ≠ Issue.unavailable) :
    Exact (Program.raise (α := α) .syntaxError) (.error ⟨stage,issue⟩) := by
  intro δ h final out
  simp only [outcome,beq_iff_eq,ite_eq_right bad,Option.some.injEq]
  constructor
  · intro r; cases r; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

theorem outside (stage : Stage) (nt : Option NT) :
    Exact (Program.issue (α := α) (.outsideFragment nt)) (.error ⟨stage,.unavailable⟩) := by
  intro δ h final out
  constructor
  · intro r; exact (SourceSuccess.issued r : False).elim
  · rintro ⟨_,eq⟩; cases eq

theorem bind (left : Exact p x)
    (right : ∀ a, x = .ok a → Exact (k a) (f a)) :
    Exact (Program.bind p k) (Except.bind x f) := by
  intro δ h final out
  rw [Conventions.question_iff]
  unfold Exact at left
  cases x with
  | ok a =>
    have tail : Exact (k a) (f a) := right a rfl
    simp only [left,outcome,Option.some.injEq,Except.ok.injEq,reduceCtorEq,and_false,
      false_and,exists_false,or_false,Except.bind]
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,r⟩; exact tail.mp r
    · exact fun result => ⟨_,_,⟨rfl,rfl⟩,tail.mpr result⟩
  | error problem =>
    simp only [left,Except.bind,outcome]
    split <;> simp [eq_comm] <;> grind

end Exact

variable {c : Config} {goal : NT} {args : List Argument} {text : JSString} {stage : Stage}

def patterns (stage : Stage) (annex : Bool) (budget : Nat) : List Node → Result Unit
  | [] => .ok ()
  | lit :: tail =>
    match SourceDecision.literal annex budget lit with
    | some true => patterns stage annex budget tail
    | some false => .error ⟨stage,.regexp⟩
    | none => .error ⟨stage,.unavailable⟩

private def Evidence (budget : Nat) (h next : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .literalValid annex lit, out => next = h ∧ ∃ pass, out = .ok pass ∧
      SourceDecision.literal annex budget lit = some pass
  | _, _, _ => True

private theorem literal_step {δ : Dispatch} {h next : Heap} {cmd : Command α}
    (budget : Nat) (step : Executes δ h cmd next out) : Evidence budget h next cmd out := by
  cases step <;> try exact True.intro
  case validLiteral good => exact ⟨rfl,true,rfl,(SourceDecision.literal_iff ..).1.mpr good⟩
  case invalidLiteral bad => exact ⟨rfl,false,rfl,(SourceDecision.literal_iff ..).2.mpr bad⟩

private def validate (annex : Bool) (xs : List Node) : Program Unit := do
  for literal in xs do
    unless ← Program.issue (.literalValid annex literal) do return ← .raise .syntaxError

private theorem literal_list (stage : Stage) (annex : Bool) (budget : Nat) (xs : List Node) :
    Exact (validate annex xs) (patterns stage annex budget xs) := by
  induction xs with
  | nil => exact Exact.done ()
  | cons lit xs ih =>
    intro δ h final out
    unfold validate
    simp only [List.forIn_cons,patterns]
    constructor
    · intro r
      cases r with
      | step cmd rest =>
        obtain ⟨rfl,pass,rfl,eq⟩ := literal_step budget cmd
        rw [eq]
        cases pass
        · cases rest; exact ⟨rfl,rfl⟩
        · exact ih.mp rest
    · cases eq : SourceDecision.literal annex budget lit with
      | none => rintro ⟨_,bad⟩; cases bad
      | some pass =>
        cases pass
        · rintro ⟨rfl,result⟩
          cases Option.some.inj result
          exact .step (.invalidLiteral ((SourceDecision.literal_iff ..).2.mp eq)) .done
        · intro run
          exact .step (.validLiteral ((SourceDecision.literal_iff ..).1.mp eq)) (ih.mpr run)

theorem literals (stage : Stage) (annex : Bool) (budget : Nat) (n : Node) :
    Exact (validateLiterals annex n)
      (patterns stage annex budget (literalOrder (Conformance.regularExpressions n))) :=
  literal_list ..

def read (stage : Stage) (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal) (text : JSString) (budget : Nat) : Result Node :=
  match Chart.totalReadSource c goal args syn (UTF16.stringToCodePoints text) budget with
  | .no _ => .error ⟨stage,.grammar⟩
  | .yes t _ =>
    Except.bind (patterns stage c.annexB budget (literalOrder (Conformance.regularExpressions t)))
      (fun _ => .ok t)

theorem read_exact (stage : Stage) (syn : LexicalAudit.syntactic goal)
    (internal : Localization.Reachable.external goal = false) (budget : Nat) :
    Exact (parseGoal c goal args text) (read stage c goal args syn text budget) := by
  intro δ h final out
  let verdict := Chart.totalReadSource c goal args syn (UTF16.stringToCodePoints text) budget
  have parser : Executes δ h (.parse c goal args (UTF16.stringToCodePoints text))
      h (.ok (Internal.value (Internal.verdict verdict))) :=
    (Internal.execution fixed syn internal _).mpr rfl
  have unique : ∀ {next payload}, Executes δ h (.parse c goal args (UTF16.stringToCodePoints text))
      next payload → next = h ∧ payload = .ok (Internal.value (Internal.verdict verdict)) :=
    fun step => Internal.deterministic fixed syn internal budget step
  change Runs _ _ _ _ _ ↔ _ ∧ outcome (match verdict with
    | .no _ => .error ⟨stage,.grammar⟩
    | .yes t _ =>
      Except.bind (patterns stage c.annexB budget (literalOrder (Conformance.regularExpressions t)))
        (fun _ => .ok t)) = _
  generalize verdict = v at parser unique ⊢
  cases v with
  | no bad =>
    constructor
    · intro r
      cases r with
      | step step rest =>
        obtain ⟨rfl,eq⟩ := unique step
        cases eq
        cases rest
        exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,eq⟩; cases Option.some.inj eq; exact .step parser .done
  | yes t parsed =>
    have law : Exact (do validateLiterals c.annexB t; return t)
        (Except.bind (patterns stage c.annexB budget (literalOrder (Conformance.regularExpressions t)))
          (fun _ => .ok t)) :=
      Exact.bind (literals _ _ _ _) fun _ _ => Exact.done _
    constructor
    · intro r
      cases r with
      | step step rest =>
        obtain ⟨rfl,eq⟩ := unique step
        cases eq
        simp only [Internal.value,Internal.verdict,Program.bind,parsed.ready,ite_true] at rest
        exact law.mp rest
    · intro yes
      refine .step parser ?_
      simp only [Internal.value,Internal.verdict,Program.bind,parsed.ready,ite_true]
      exact law.mpr yes

end Ecma262.Runtime.DynamicEarlyAudit
