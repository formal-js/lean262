module

public import Ecma262.Grammar.Chart.DoWhile
public import Ecma262.Grammar.Chart.Failure.Selection

@[expose] public section

namespace Ecma262.Grammar.Chart.Failure
open ASI StableGoal

variable {c : Config} {goal : NT} {args : List Argument} {ε α : Type}
  {before : Stream} {first r t ins : Bool} {pending src chunk rest : Source}
  {find : Lookup c ε} {oracle : StableGoal.Oracle c goal args ε}
  {tests : PrefixTests c goal args ε} {syn : LexicalAudit.syntactic goal = true}

/-- Reject only when the chart excludes every insertible role.
Any inconclusive result leaves both branches available. -/
def gate (check : RoleOracle c goal args ε) (before : Stream) : Bool :=
  match check before semi [] with
  | .ok (.isFalse _) => false
  | _ => true

def Safe (c : Config) (goal : NT) (args : List Argument) (allow : Stream → Bool) : Prop :=
  ∀ before, CanInsert c goal args before semi [] → allow before = true

theorem safe (check : RoleOracle c goal args ε) : Safe c goal args (gate check) := by
  intro before hit
  unfold gate
  split
  · rename_i no _
    exact (no hit).elim
  · rfl

theorem unrestricted : Safe c goal args (fun _ => true) := fun _ _ => rfl

/-- The suffix following a virtual semicolon can be dropped even for
lookahead within a previously completed sibling. The empty-suffix
filter tests the role only, without imposing the actual EOF rule. -/
theorem eligible (syn : LexicalAudit.syntactic goal = true)
    (site : BeforeToken c goal args before nextToken suffixOfToken role)
    (path : atToken c goal args before semi suffix role false kind) :
    CanInsert c goal args before semi [] := by
  refine ⟨role,false,kind,LexicalAudit.changeContinuation path
    (by simpa [LexicalAudit.syntaxAtoms] using syn) rfl [],?_,rfl⟩
  cases site with
  | offending _ ok | restricted _ ok =>
    simp only [insertSemicolon,Bool.and_eq_true] at ok
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ok.1,rfl⟩

variable {allow : Stream → Bool}

theorem keep_choice (syn : LexicalAudit.syntactic goal = true)
    (good : Safe c goal args allow) (index : Nat) (old : Found c goal args before first src)
    (step : Longest c (chooseGoal first r t) src chunk rest)
    (steps : Steps c goal args before (⟨chunk,containsLT pending,pending⟩ :: xs)
      tokens (emitMask ins ++ mask) positions)
    (paths : Paths c goal args before tokens positions) :
    ins ∈ InsertionStrategy.guided index before (some (old.token pending)) ∧
      (ins && !allow before) = false ∧
      ∃ out rs, Steps c goal args
        (before ++ emitTokens ins ⟨chunk,containsLT pending,pending⟩) xs out mask rs ∧
        Paths c goal args (before ++ emitTokens ins ⟨chunk,containsLT pending,pending⟩) out rs := by
  cases ins with
  | false =>
    cases steps with
    | copy _ tail =>
      exact ⟨by unfold InsertionStrategy.guided; dsimp only; split <;> simp,rfl,_,_,tail,paths.tail⟩
  | true =>
    cases steps with
    | insert site tail =>
      obtain ⟨_,_,_,prior⟩ := old.valid
      obtain ⟨_,path⟩ := paths.first
      exact ⟨InsertionStrategy.guided_keeps_site index prior step site path,
        by simp [good before (eligible syn site path)],_,_,tail,by
        simpa [emitTokens] using paths.tail.tail⟩

/-- Completeness of the *existing* contextual search when it returns a
definitive miss. A legal Steps witness fixes the insertion branch, even
if the original and post-insertion lexical goals scan different tokens.
Each recursive call follows one constructor of the actual Lexed proof. -/
theorem searched (good : Safe c goal args allow) (lex : Lexed c goal args before first pending gs src xs mask)
    (steps : Steps c goal args before xs tokens mask positions)
    (paths : Paths c goal args before tokens positions)
    (index : Nat) (accept : StableGoal.Result c goal args before first pending src → Except ε (Option α))
    (miss : StableGoal.scanFromSource find oracle (rejectOracle syn tests) .guided allow
      index before first pending src accept = .ok none) :
    ∃ result, result.original = xs ∧ result.marks = mask ∧ accept result = .ok none := by
  induction lex generalizing tokens positions index with
  | eof optional =>
    rw [StableGoal.scanFromSource] at miss
    have both := ContextSearch.tryChoices_none _ _ |>.mp miss
    rcases optional with rfl | rfl
    · exact ⟨.eof false,rfl,rfl,both false (by simp [InsertionStrategy.guided])⟩
    · exact ⟨.eof true,rfl,rfl,both true (by simp [InsertionStrategy.guided])⟩
  | @discard before first r t source chunk rest pending gs xs mask ctx step skip tail ih =>
    cases source with
    | nil => exact False.elim (Nat.not_lt_zero _ (ContextSearch.progress step))
    | cons hd tl =>
      rw [StableGoal.scanFromSource] at miss
      cases query : StableGoal.select find oracle before first (hd :: tl) with
      | error => simp [query,Bind.bind,Except.bind] at miss
      | ok answer =>
        cases answer with
        | none => exact False.elim (select_none query ctx step)
        | some found =>
          have eq := same found ctx step
          obtain ⟨text,suffix,tr,valid⟩ := found
          change text = chunk ∧ suffix = rest at eq
          obtain ⟨rfl,rfl⟩ := eq
          cases tr with
          | isFalse no => exact False.elim (no skip)
          | isTrue _ =>
            simp only [query,Bind.bind,Except.bind] at miss
            obtain ⟨result,xsEq,marksEq,declined⟩ := ih steps paths index _ miss
            exact ⟨.discard valid skip result,xsEq,marksEq,declined⟩
  | @emit ins before first r t pending source chunk rest gs xs mask ctx probe step keep tail ih =>
    cases source with
    | nil => exact False.elim (Nat.not_lt_zero _ (ContextSearch.progress step))
    | cons hd tl =>
      rw [StableGoal.scanFromSource] at miss
      cases query : StableGoal.select find oracle before first (hd :: tl) with
      | error => simp [query,Bind.bind,Except.bind] at miss
      | ok answer =>
        cases answer with
        | none => exact False.elim (selected query ctx probe step keep)
        | some old =>
          have ok := old_kept old ctx probe step keep
          obtain ⟨member,passed,out,rs,suffixSteps,nextPaths⟩ :=
            keep_choice syn good index old step steps paths
          simp only [query,Bind.bind,Except.bind] at miss
          cases trivia : old.skip with
          | isTrue skip => exact False.elim (ok skip)
          | isFalse no =>
            rw [trivia] at miss
            have attempt := (ContextSearch.tryChoices_none _ _).mp miss ins member
            simp only [passed,Bool.false_eq_true,↓reduceIte] at attempt
            cases chosen : StableGoal.choose find oracle (rejectOracle syn tests) pending old no ins with
            | error => simp [chosen] at attempt
            | ok ans =>
              cases ans with
              | none => exact False.elim (choose_none old no ctx probe step keep chosen)
              | some fresh =>
                have eq := same fresh.read ctx step
                obtain ⟨⟨text,suffix,tr,valid⟩,freshKeep,freshProbe⟩ := fresh
                change text = chunk ∧ suffix = rest at eq
                obtain ⟨rfl,rfl⟩ := eq
                simp only [chosen,Found.token] at attempt
                obtain ⟨result,xsEq,marksEq,declined⟩ := ih suffixSteps nextPaths (index+1) _ attempt
                refine ⟨.emit ins valid freshProbe freshKeep result,?_,?_,declined⟩
                · simp only [StableGoal.Result.emit,xsEq]
                · simp only [StableGoal.Result.emit,marksEq]

end Ecma262.Grammar.Chart.Failure
