module

public import Ecma262.Runtime.SourceRejection.Forward
public import Ecma262.Runtime.SourceSuccess

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceRejection
open Grammar Conformance SourceSuccess

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {δ : Dispatch} {h h' : Heap} {r : Realm} {opts : ScriptSyntax.Options}
    {tree : Node} {src : Source} {errors : SyntaxErrors} {host : Option Nat}

/-- Evidence for each command in the *failure* branches of the parser
and its reporter. An unsupported fragment has no execution derivation. -/
private def FailureEvidence (h h' : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .newObject c, .ok o => h.objects o = none ∧ h' = h.set o c
  | _, .newObject _, .error _ | _, .newScript _, .error _ | _, .newModule _, .error _ => False
  | _, .literalValid mode lit, .ok false => h' = h ∧ RegExp.literalEarlyError mode lit
  | _, .parse c goal args src, .ok none =>
    h' = h ∧ (ParseFailure c goal args src ∨ SupplementalFailure c goal args src)
  | _, _, _ => True

private theorem failureEvidence {op : Command α} {out : Outcome α} (cmd : Executes δ h op h' out) :
    FailureEvidence h h' op out := by
  cases cmd <;> try exact True.intro
  case alloc fresh => exact ⟨fresh,rfl⟩
  case invalidLiteral bad => exact ⟨rfl,bad⟩
  case parseFailure bad => exact ⟨rfl,.inl bad⟩
  case rejected bad => exact ⟨rfl,.inl (.of_cannotParse bad)⟩
  case supplementalRejected bad => exact ⟨rfl,.inr bad⟩

private theorem failureIssued {op : Command α} {out : Outcome α}
    (run : Runs δ h (Program.issue op) h' out) : FailureEvidence h h' op out := by
  cases run with
  | step cmd rest => cases rest; exact failureEvidence cmd

/-- The reporter can neither manufacture a diagnostic without an actual
syntax fault nor augment its list with arbitrary additional addresses. -/
theorem reportedError {p : Program α}
    (run : Runs δ h (reportSyntaxErrors r p) h' (.ok (.error errors))) :
    ∃ mid, Runs δ h p mid (.error (.fault .syntaxError)) ∧
      mid.objects errors.first = none ∧ h' = diagnosed r mid errors.first ∧ errors.more = [] := by
  unfold reportSyntaxErrors at run
  obtain ⟨mid,out,first,rest⟩ := bind_ok run
  cases out with
  | ok a => cases rest
  | error err =>
    cases err <;> try cases rest
    case fault f =>
      cases f <;> try cases rest
      case syntaxError.step effect tail =>
        obtain ⟨_,_,allocate,last⟩ := bind_ok tail
        cases last
        cases allocate
        obtain ⟨fresh,eq⟩ := failureEvidence effect
        exact ⟨mid,uncapture first,fresh,eq,rfl⟩

theorem invalidLiteral
    (run : Runs δ h (validateLiterals mode tree) h' (.error (.fault .syntaxError))) :
    h' = h ∧ ∃ lit ∈ regularExpressions tree, RegExp.literalEarlyError mode lit := by
  suffices go : ∀ xs : List Node,
      Runs δ h (do
        for literal in xs do
          unless ← Program.issue (.literalValid mode literal) do return ← .raise .syntaxError)
          h' (.error (.fault .syntaxError)) →
      h' = h ∧ ∃ lit ∈ xs, RegExp.literalEarlyError mode lit from by
        obtain ⟨eq,l,mem,bad⟩ := go _ run
        exact ⟨eq,l,mem_literalOrder.mp mem,bad⟩
  intro xs
  induction xs with
  | nil => intro r; cases r
  | cons x xs ih =>
    simp only [List.forIn_cons]
    intro r
    cases r with
    | step effect rest =>
      rename_i mid response
      cases response with
      | error => exact False.elim (evidence effect)
      | ok value =>
        cases value with
        | false =>
          cases rest
          obtain ⟨eq,bad⟩ := failureEvidence effect
          exact ⟨eq,x,.head _,bad⟩
        | true =>
          have eq : mid = h := (evidence effect).1
          subst mid
          obtain ⟨eq,l,mem,bad⟩ := ih rest
          exact ⟨eq,l,.tail _ mem,bad⟩

private theorem checkFailed {result : ModuleResult Unit}
    (run : Runs δ h (checkSourceResult result) h' (.error (.fault .syntaxError))) :
    h' = h ∧ result = .error .syntaxError := by
  cases result with
  | ok u => cases u; cases run
  | error e =>
    cases e
    all_goals first | exact False.elim (issued run) | cases run; exact ⟨rfl,rfl⟩

private theorem translationFailed {gap : Syntax.Gap}
    (run : Runs δ h (syntaxFailure (α := α) gap) h' (.error (.fault .syntaxError))) :
    h' = h ∧ gap = .syntaxError := by
  cases gap
  all_goals first | exact False.elim (issued run) | cases run; exact ⟨rfl,rfl⟩

/-- A fault either has an independent grammar/early-error witness, or
a particular accepted tree reached an additional translation check. -/
def Cause (entry : SourceCode.Entry) (features : SourceCode.Features) (src : Source)
    (translationError : Node → Prop) : Prop :=
  rejected entry features src ∨
  ∃ t, SourceCode.Accepted entry features src t ∧ translationError t

private theorem classify {entry : SourceCode.Entry} {next : Node → Program α}
    {problem : Node → Prop}
    (last : ∀ {t a b}, Runs δ a (next t) b (.error (.fault .syntaxError)) →
      b = a ∧ problem t)
    (run : Runs δ h (parseThen r opts entry src next) h' (.error (.fault .syntaxError))) :
    h' = h ∧ Cause entry (sourceFeatures r opts) src problem := by
  cases run with
  | step cmd rest =>
    rename_i mid response
    cases response with
    | error => exact False.elim (evidence cmd)
    | ok value =>
      cases value with
      | none =>
        cases rest
        obtain ⟨eq,reject⟩ := failureEvidence cmd
        refine ⟨eq,.inl ?_⟩
        exact reject.imp_right (.inl ·)
      | some t =>
        have data : mid = h ∧ ASI.RefinedText (entry.config (sourceFeatures r opts))
            entry.goal [] src t := evidence cmd
        obtain ⟨rfl,parsed⟩ := data
        simp only [Program.bind,parsed.ready,ite_true] at rest
        rcases Conventions.question_iff.mp rest with ⟨_,_,lits,tail⟩ | ⟨_,lits,eq⟩
        · obtain ⟨rfl,regular⟩ := sourceValidated lits
          rcases Conventions.question_iff.mp tail with ⟨_,_,checks,work⟩ | ⟨_,checks,eq⟩
          · obtain ⟨rfl,ok⟩ := SourceSuccess.checked checks
            obtain ⟨eq,bad⟩ := last work
            exact ⟨eq,.inr ⟨t,accepted parsed ok regular,bad⟩⟩
          · cases eq
            obtain ⟨eq,bad⟩ := checkFailed checks
            exact ⟨eq,.inl (.inr (.inr (.inr ⟨t,parsed,.inl bad⟩)))⟩
        · cases eq
          unfold sourceLiterals at lits
          split at lits
          · rename_i err
            cases lits
            exact ⟨rfl,.inl (.inr (.inr (.inr ⟨t,parsed,.inl err⟩)))⟩
          · obtain ⟨eq,bad⟩ := invalidLiteral lits
            exact ⟨eq,.inl (.inr (.inr (.inr ⟨t,parsed,.inr bad⟩)))⟩

def ScriptError (r : Realm) (opts : ScriptSyntax.Options) (tree : Node) : Prop :=
  ScriptSyntax.translatedScript r opts {annexB := r.browser} tree = .error .syntaxError

def ModuleError (r : Realm) (opts : ScriptSyntax.Options) (tree : Node) : Prop :=
  ModuleBody.compile r tree opts = .error .syntaxError

theorem scriptCodeError
    (run : Runs δ h (parseScriptCode r (.points src) opts) h' (.error (.fault .syntaxError))) :
    h' = h ∧ Cause .script (sourceFeatures r opts) src (ScriptError r opts) := by
  apply classify (r := r) (opts := opts) (next := afterScript r opts) _ run
  intro t a b work
  unfold afterScript at work
  unfold ScriptError
  split at work
  · obtain ⟨eq,rfl⟩ := translationFailed work
    exact ⟨eq,by assumption⟩
  · cases work

theorem moduleCodeError
    (run : Runs δ h (parseModule r src host opts) h' (.error (.fault .syntaxError))) :
    h' = h ∧ Cause .module (sourceFeatures r opts) src (ModuleError r opts) := by
  apply classify (r := r) (opts := opts) (next := afterModule r opts host) _ run
  intro t a b work
  unfold afterModule at work
  unfold ModuleError
  split at work
  · obtain ⟨eq,rfl⟩ := translationFailed work
    exact ⟨eq,by assumption⟩
  · exact False.elim (failureIssued work)

/-- Exact state transition of a failed parse. -/
structure Reported (r : Realm) (h h' : Heap) (errors : SyntaxErrors) : Prop where
  fresh : h.objects errors.first = none
  wrote : h' = diagnosed r h errors.first
  single : errors.more = []

theorem Reported.diagnostic (report : Reported r h h' errors) :
    syntaxDiagnostic r h' errors := by
  obtain ⟨first,more⟩ := errors
  obtain ⟨_,rfl,rfl⟩ := report
  exact SourceRejection.diagnostic _ _ _

theorem Reported.scripts (report : Reported r h h' errors) : h'.scripts = h.scripts := by
  rw [report.wrote]; rfl

theorem Reported.modules (report : Reported r h h' errors) : h'.modules = h.modules := by
  rw [report.wrote]; rfl

theorem scriptError
    (run : Runs δ h (parseScript r (.points src) host opts) h' (.ok (.error errors))) :
    Reported r h h' errors ∧ Cause .script (sourceFeatures r opts) src (ScriptError r opts) := by
  unfold parseScript at run
  obtain ⟨_,work,fresh,eq,single⟩ := reportedError run
  rcases Conventions.question_iff.mp work with ⟨_,_,_,store⟩|⟨_,parse,fault⟩
  · exact False.elim (failureIssued store)
  · cases fault
    obtain ⟨rfl,cause⟩ := scriptCodeError parse
    exact ⟨⟨fresh,eq,single⟩,cause⟩

theorem moduleError
    (run : Runs δ h (parseSourceModule r (.points src) host opts) h' (.ok (.error errors))) :
    Reported r h h' errors ∧ Cause .module (sourceFeatures r opts) src (ModuleError r opts) := by
  obtain ⟨_,work,fresh,eq,single⟩ := reportedError run
  obtain ⟨rfl,cause⟩ := moduleCodeError work
  exact ⟨⟨fresh,eq,single⟩,cause⟩

theorem patterns_checked {annexB : Bool} (valid : patterns annexB tree) :
    ∀ l ∈ regularExpressions tree, RegExp.isValidRegularExpressionLiteral annexB l := by
  induction tree using Supplemental.childrenInduction with
  | step n ih =>
    have below (xs : List Node) (all : ∀ p ∈ xs.map (patterns annexB), p)
        (step : ∀ n ∈ xs, patterns annexB n →
          ∀ l ∈ regularExpressions n, RegExp.isValidRegularExpressionLiteral annexB l) :
        ∀ l ∈ (xs.map regularExpressions).flatten, RegExp.isValidRegularExpressionLiteral annexB l := by
      intro l mem
      obtain ⟨_,ls,lit⟩ := List.mem_flatten.mp mem
      obtain ⟨child,m,rfl⟩ := List.mem_map.mp ls
      exact step child m (all _ (List.mem_map_of_mem m)) l lit
    cases n with
    | terminal => intro l m; cases m
    | production nt ts env xs =>
      unfold patterns at valid
      unfold regularExpressions
      rw [Node.fold,Supplemental.fold_children] at valid ⊢
      exact below xs valid ih
    | token nt t xs =>
      by_cases re : nt = .RegularExpressionLiteral
      · subst nt
        intro l mem
        rw [List.mem_singleton.mp mem]
        exact valid
      unfold patterns at valid
      unfold regularExpressions
      rw [Node.fold,Supplemental.fold_children] at valid ⊢
      split at valid
      · rename_i eq; exact False.elim (re (Node.token.inj eq).1)
      split
      · rename_i eq; exact False.elim (re (Node.token.inj eq).1)
      exact below xs valid ih

theorem validLiterals {annexB : Bool} (valid : patterns annexB tree) :
    Runs δ h (validateLiterals annexB tree) h (.ok ()) := by
  suffices go : ∀ xs : List Node,
      (∀ l ∈ xs, RegExp.isValidRegularExpressionLiteral annexB l) →
      Runs δ h (do
        for literal in xs do
          unless ← Program.issue (.literalValid annexB literal) do return ← .raise .syntaxError)
          h (.ok ()) from
    go _ (fun l m => patterns_checked valid l (mem_literalOrder.mp m))
  intro xs
  induction xs with
  | nil => exact fun _ => .done
  | cons x xs ih =>
    simp only [List.forIn_cons]
    intro ok
    exact .step (.validLiteral (ok x (.head _))) (ih fun y mem => ok y (.tail _ mem))

/-- Whenever an accepted tree reaches a translation-specific error, the
actual parser can return that diagnostic. This implication does not need
a hypothesis about the uniqueness of the grammar tree. -/
theorem afterAccepted {entry : SourceCode.Entry} {next : Node → Program α}
    (ok : SourceCode.Accepted entry (sourceFeatures r opts) src tree)
    (last : Runs δ h (next tree) h' result) :
    Runs δ h (parseThen r opts entry src next) h' result := by
  refine .step (.parse ok.parsed) ?_
  change Runs δ h (if runtimeCoversReady tree = true then _ else _) h' _
  rw [ite_eq_left ok.parsed.ready]
  have literal : patterns r.browser tree := ok.patterns.2
  rw [ok.errors]
  apply Runs.bind_normal (validLiterals literal)
  unfold checkSource
  rw [ok.errors]
  exact last

theorem scriptError_iff :
    Runs δ h (parseScript r (.points src) host opts) h' (.ok (.error errors)) ↔
      Reported r h h' errors ∧ Cause .script (sourceFeatures r opts) src (ScriptError r opts) := by
  refine ⟨scriptError,?_⟩
  obtain ⟨o,more⟩ := errors
  rintro ⟨⟨fresh,rfl,rfl⟩,bad|⟨tree,ok,problem⟩⟩
  · exact script bad fresh
  · apply report _ fresh
    apply Runs.bind_abrupt
    apply afterAccepted (next := afterScript r opts) ok
    unfold afterScript
    rw [show ScriptSyntax.translatedScript r opts {annexB := r.browser} tree = _ from problem]
    exact .done

theorem moduleError_iff :
    Runs δ h (parseSourceModule r (.points src) host opts) h' (.ok (.error errors)) ↔
      Reported r h h' errors ∧ Cause .module (sourceFeatures r opts) src (ModuleError r opts) := by
  refine ⟨moduleError,?_⟩
  obtain ⟨o,more⟩ := errors
  rintro ⟨⟨fresh,rfl,rfl⟩,bad|⟨tree,ok,problem⟩⟩
  · exact sourceModule bad fresh
  · apply report _ fresh
    apply afterAccepted (next := afterModule r opts host) ok
    unfold afterModule
    rw [show ModuleBody.compile r tree opts = _ from problem]
    exact .done

end Ecma262.Runtime.SourceRejection
