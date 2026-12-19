module

public import Ecma262.Runtime.LoopAudit.Scope

@[expose] public section

namespace Ecma262.Runtime.SwitchAudit
open ReferenceRecords
open ArgumentAudit (followed_assoc)

variable {δ : Dispatch} {r : Realm} {input : Value}

/-- CaseClauseIsSelected (lines 23296–23316). The expression and its
GetValue may each have effects. The StatementList does not participate. -/
theorem run_selected (clause : CaseClause) :
    run δ (caseSelected r input clause) =
      followed (evaluateValue δ r clause.selector) fun selector =>
        success (input.isStrictlyEqual selector) := by
  simp only [caseSelected,Bind.bind,pure,run_bind,run_eval,run_done]

/-- One update of resultValue, carrying the last nonempty value through
break or continue. A throw or return already has a value of its own. -/
def next (prior : Value) (more : Value → Effect Completion) (c : Completion) : Effect Completion :=
  let resultValue := c.value.getD prior
  match c with
  | .normal _ => more resultValue
  | _ => success (c.updateEmpty resultValue)

def execute (δ : Dispatch) : List Statement → Value → Effect Completion
  | [], v => success (.normal (some v))
  | s :: ss, v => followed (run δ s) (next v (execute δ ss))

/-- The compiler seeds its statement sequence with a synthetic completion
that carries the accumulator. It never evaluates an extra selector. -/
theorem run_execute (bodies : List Statement) (v : Value) :
    run δ (sequence (.done (.normal (some v)) :: bodies)) = execute δ bodies v := by
  induction bodies generalizing v with
  | nil => exact run_done _
  | cons s ss ih =>
    rw [execute]
    simp only [sequence,List.forIn_cons,Bind.bind,Program.bind_assoc] at ih ⊢
    have done {α β : Type} (v : α) (k : α → Program β) : Program.bind (.done v) k = k v := rfl
    simp only [pure,done,carry,Program.bind_assoc]
    rw [run_bind]
    congr 1
    funext c
    rcases c with (_|w)|_|_|⟨_|_,_⟩|⟨_|_,_⟩
    · exact ih v
    · exact ih w
    all_goals exact run_done _

/-- Until a match, read selectors left to right. After a match,
fall through all remaining bodies without reading another selector. -/
def search (δ : Dispatch) (r : Realm) (input : Value) (extra : List Statement)
    (miss : Effect Completion) : List CaseClause → Effect Completion
  | [] => miss
  | c :: cs => followed (evaluateValue δ r c.selector) fun selector =>
    if input.isStrictlyEqual selector then
      execute δ (c.body :: (cs.map CaseClause.body ++ extra)) .undefined
    else search δ r input extra miss cs

def resume (δ : Dispatch) (cs : List CaseClause) (extra : List Statement)
    (miss : Effect Completion) : Option Nat → Effect Completion
  | none => miss
  | some i => execute δ ((cs.drop i).map CaseClause.body ++ extra) .undefined

/-- The index search can be fused with its continuation. All abrupt
selector results bypass both the no-match and the fall-through paths. -/
theorem search_eq (cs : List CaseClause) (extra : List Statement) (miss : Effect Completion) :
    followed (run δ (selectedIndex r input cs)) (resume δ cs extra miss) =
      search δ r input extra miss cs := by
  induction cs with
  | nil => simp only [selectedIndex,pure,run_done,followed_success,resume,search]
  | cons c cs ih =>
    simp only [selectedIndex,Bind.bind,pure,run_bind,run_selected,run_if,run_done,followed_assoc,
      followed_success,search]
    congr 1
    funext selector
    split
    · rw [followed_success]
      rfl
    rw [followed_assoc]
    simp only [followed_success]
    rw [← ih]
    congr 1
    funext i
    cases i <;> rfl

/-- CaseBlockEvaluation (lines 23229–23294). If there is a default,
the second pass over the second group is executed with no selectors.
It is reachable only on a first-group match or when neither group matches. -/
def block (δ : Dispatch) (r : Realm) (input : Value) (cases : CaseBlock) : Effect Completion :=
  match cases.defaultPart with
  | none =>
    search δ r input [] (success (.normal (some .undefined))) cases.beforeDefault
  | some (fallback,after) =>
    let rest := fallback :: after.map CaseClause.body
    let second := search δ r input [] (execute δ rest .undefined) after
    search δ r input rest second cases.beforeDefault

theorem run_block (cases : CaseBlock) :
    run δ (caseBlockEvaluation r input cases) = block δ r input cases := by
  obtain ⟨before,_|⟨fallback,after⟩⟩ := cases
  · rw [block,← search_eq]
    simp only [caseBlockEvaluation,Bind.bind,run_bind]
    congr 1
    funext i
    cases i <;> simp [run_execute,resume,execute]
  simp only [block]
  rw [← search_eq,← search_eq]
  simp only [caseBlockEvaluation,Bind.bind,run_bind]
  congr 1
  funext i
  cases i with
  | some i =>
    simp only [Option.isSome_some,ite_true,Option.getD_some,run_execute,
      resume]
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false,resume,run_bind]
    congr 1
    funext j
    cases j <;> simp [run_execute,resume]

def Filled (f : Effect Completion) : Prop :=
  ∀ h final c, f h final (.ok c) → ∃ v, c.value = some v

theorem filled_execute (ss : List Statement) (v : Value) : Filled (execute δ ss v) := by
  induction ss generalizing v with
  | nil =>
    rintro _ _ _ ⟨_,eq⟩
    cases eq
    exact ⟨v,rfl⟩
  | cons s ss ih =>
    intro h final c ok
    rw [execute,followed_ok] at ok
    obtain ⟨mid,step,_,e⟩ := ok
    cases step with
    | normal val => exact ih (val.getD v) mid final c e
    | _ => cases e.2; exact ⟨_,Completion.update_fills ..⟩

theorem filled_search (cs : List CaseClause) (extra : List Statement) {miss : Effect Completion}
    (ok : Filled miss) : Filled (search δ r input extra miss cs) := by
  induction cs with
  | nil => exact ok
  | cons c cs ih =>
    intro h final answer ran
    rw [search,followed_ok] at ran
    obtain ⟨mid,_,_,step⟩ := ran
    split at step
    · exact filled_execute _ _ mid final answer step
    exact ih mid final answer step

/-- Every completed CaseBlock has a value, including an unmatched
switch with no default and outward break or continue completions. -/
theorem filled_block (cases : CaseBlock) : Filled (block δ r input cases) := by
  obtain ⟨before,_|⟨fallback,after⟩⟩ := cases
  · apply filled_search
    rintro _ _ _ ⟨_,eq⟩
    cases eq
    exact ⟨_,rfl⟩
  exact filled_search _ _ (filled_search _ _ (filled_execute _ _))

end Ecma262.Runtime.SwitchAudit
