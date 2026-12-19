module

public import Ecma262.Runtime.ArgumentAudit.Spread
public import Ecma262.Runtime.Template

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArgumentAudit
open ReferenceRecords

/-- The specification extends the preceding List directly. A normal
argument appends one value. A spread performs the sync iterator loop
on the same preceding list. -/
def extend (δ : Dispatch) (r : Realm) (item : ArgumentItem)
    (previous : List Value) : Effect (List Value) :=
  match item with
  | .single expr => followed (evaluateValue δ r expr) fun value => success (previous ++ [value])
  | .spread expr =>
    followed (evaluateValue δ r expr) fun source =>
    followed (sync δ r source) fun it => Collect δ r it previous

def arguments (δ : Dispatch) (r : Realm) :
    List ArgumentItem → List Value → Effect (List Value)
  | [], previous => success previous
  | item :: rest, previous => followed (extend δ r item previous) (arguments δ r rest)

variable {δ : Dispatch} {r : Realm} {h final : Heap}

theorem append (items tail : List ArgumentItem) (previous : List Value) :
    arguments δ r (items ++ tail) previous =
      followed (arguments δ r items previous) (arguments δ r tail) := by
  induction items generalizing previous with
  | nil => simp only [List.nil_append,arguments,followed_success]
  | cons item items ih =>
    simp only [List.cons_append,arguments,followed_assoc]
    congr 1; exact funext ih

theorem snoc (items : List ArgumentItem) (last : ArgumentItem) :
    arguments δ r (items ++ [last]) [] =
      followed (arguments δ r items []) (extend δ r last) := by
  rw [append]
  congr 1
  funext previous
  simp only [arguments,followed_done]

private def add (r : Realm) (item : ArgumentItem) (args : List Value) :
    Program (ForInStep (List Value)) :=
  match item with
  | .single expr => do return .yield (args ++ [← evalValue r expr])
  | .spread expr => do
    let it ← getSyncIterator r (← evalValue r expr)
    return .yield (args ++ (← it.toList r))

private def fold (r : Realm) (items : List ArgumentItem) (previous : List Value) : Arguments :=
  Program.bind (forIn items previous (add r)) Program.done

private theorem run_add (item : ArgumentItem) (previous : List Value) :
    run δ (add r item previous) =
      followed (extend δ r item previous) (fun values => success (.yield values)) := by
  cases item with
  | single =>
    simp only [add,extend,Bind.bind,pure,run_bind,run_eval,run_done,followed_assoc,followed_success]
  | spread expr =>
    simp only [add,extend,Bind.bind,pure,run_bind,run_eval,run_sync,run_list,run_done,followed_assoc]
    congr 1
    funext source
    congr 1
    funext it
    have same := collect_append (δ := δ) (r := r) (it := it) previous []
    rw [List.append_nil] at same
    rw [← same]
    simp only [followed_assoc,followed_success]

private theorem run_fold (items : List ArgumentItem) (previous : List Value) :
    run δ (fold r items previous) = arguments δ r items previous := by
  induction items generalizing previous with
  | nil => exact run_done _
  | cons item rest ih =>
    unfold fold
    rw [List.forIn_cons]
    simp only [Bind.bind,Program.bind_assoc,run_bind,run_add,arguments,followed_assoc,followed_success]
    congr 1
    funext args
    simpa only [fold,run_bind] using ih args

/-- A bidirectional execution theorem for arbitrary lists, including
arbitrarily many spreads and partial progress before abrupt completion. -/
theorem run_arguments (items : List ArgumentItem) :
    run δ (argumentListEvaluation r items) = arguments δ r items [] :=
  run_fold items []

theorem arguments_iff {items : List ArgumentItem} :
    Runs δ h (argumentListEvaluation r items) final out ↔ arguments δ r items [] h final out := by
  change run δ _ _ _ _ ↔ _
  rw [run_arguments]

theorem prefix_failure (failed : Runs δ h (argumentListEvaluation r items) final (.error err))
    (rest : List ArgumentItem) :
    Runs δ h (argumentListEvaluation r (items ++ rest)) final (.error err) := by
  rw [arguments_iff,append,followed_error]
  exact .inl (arguments_iff.mp failed)

theorem run_substitutions (exprs : List Evaluation) :
    run δ (substitutionEvaluation r exprs) =
      arguments δ r (exprs.map ArgumentItem.single) [] := by
  suffices aux : ∀ (items : List Evaluation) (prev : List Value),
      arguments δ r (items.map ArgumentItem.single) prev =
        followed (run δ (substitutionEvaluation r items)) fun values => success (prev ++ values) by
    rw [aux]
    simp only [List.nil_append,followed_done]
  intro items
  induction items with
  | nil => intro prev; simp only [List.map_nil,arguments,substitutionEvaluation,pure,run_done,
      followed_success,List.append_nil]
  | cons expr items ih =>
    intro prev
    simp only [List.map_cons,arguments,extend,substitutionEvaluation,Bind.bind,pure,run_bind,run_eval,
      run_done,followed_assoc,followed_success,ih,List.append_assoc,List.singleton_append]

theorem run_template (site : TemplateSite) (parts : List Grammar.TemplatePart)
    (subs : List Evaluation) :
    run δ (templateArguments r site parts subs) =
      followed (run δ (getTemplateObject r site parts)) fun template =>
      followed (arguments δ r (subs.map ArgumentItem.single) []) fun values =>
        success (.object template :: values) := by
  simp only [templateArguments,Bind.bind,pure,run_bind,run_substitutions,run_done]

end Ecma262.Runtime.ArgumentAudit
