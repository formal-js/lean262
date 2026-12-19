module

public import Ecma262.Runtime.Statement
public import Ecma262.Runtime.ReferenceRecords.Operators

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DeclarationAudit

/-- Pull one item out of the compiler's flattened list. The lexical
case resolves before evaluating the initializer, and registers a
resource before initializing its binding. -/
def lexicalStep (r : Realm) (strict : Bool) (kind : Option DisposeKind) :
    BindingItem → Program Unit
  | .identifier n init => do
    let ref ← resolveBinding n strict
    let v ← match init with
      | none => pure Value.undefined
      | some rhs => rhs.evaluate r (some n)
    if let some dispose := kind then
      let .binding env _ := ref.base | required none
      addDisposableResource r env v dispose
    initializeReferencedBinding ref v
  | .pattern eval bindPattern => do
    let v ← evalValue r eval
    bindPattern v (← currentContext).lexical

def varStep (r : Realm) (strict : Bool) : BindingItem → Program Unit
  | .identifier _ none => pure ()
  | .identifier n (some rhs) => do
    let ref ← resolveBinding n strict
    let v ← rhs.evaluate r (some n)
    putValue r (.ref ref) v
  | .pattern eval bindPattern => do
    let v ← evalValue r eval
    bindPattern v none

variable {r : Realm} {strict : Bool} {kind : Option DisposeKind}

theorem binding_cons (item : BindingItem) (items : List BindingItem) :
    bindingEvaluation r strict kind (item :: items) =
      Program.bind (lexicalStep r strict kind item) (fun _ =>
        bindingEvaluation r strict kind items) := by
  rcases item with ⟨n,_|rhs⟩|⟨e,p⟩
  all_goals
    simp only [bindingEvaluation,lexicalStep,List.forIn_cons,Bind.bind,pure,Program.bind_assoc,Ecma262.Runtime.Program.done_bind]
  all_goals
    congr 1
    funext ref
    try
      congr 1
      funext v
    cases kind <;> cases ref with
    | mk base strict => cases base <;> simp only [Program.bind_assoc,Ecma262.Runtime.Program.done_bind]

theorem var_cons (item : BindingItem) (items : List BindingItem) :
    variableStatement r strict (item :: items) =
      Program.bind (varStep r strict item) (fun _ => variableStatement r strict items) := by
  rcases item with ⟨n,_|rhs⟩|⟨e,p⟩ <;>
    simp only [variableStatement,varStep,List.forIn_cons,Bind.bind,pure,Program.bind_assoc,Ecma262.Runtime.Program.done_bind]

open ReferenceRecords

/-- A successful step supplies the heap for the next step. The empty
list contributes the chosen final value and no effects. -/
def steps (step : BindingItem → Effect Unit) (result : α) : List BindingItem → Effect α
  | [] => success result
  | item :: rest => followed (step item) (fun _ => steps step result rest)

variable {δ : Dispatch} {items : List BindingItem} {h final : Heap}

theorem lexical_cons (item : BindingItem) (items : List BindingItem) :
    lexicalDeclaration r strict kind (item :: items) =
      Program.bind (lexicalStep r strict kind item) (fun _ =>
        lexicalDeclaration r strict kind items) := by
  simp only [lexicalDeclaration,Bind.bind,binding_cons,Program.bind_assoc]

theorem run_binding_list :
    run δ (bindingEvaluation r strict kind items) =
      steps (fun item => run δ (lexicalStep r strict kind item)) () items := by
  induction items with
  | nil => exact run_done ()
  | cons item rest ih => rw [binding_cons,steps,run_bind,ih]

theorem run_lexical :
    run δ (lexicalDeclaration r strict kind items) =
      steps (fun item => run δ (lexicalStep r strict kind item)) (.normal none) items := by
  induction items with
  | nil => exact run_done _
  | cons item rest ih => rw [lexical_cons,steps,run_bind,ih]

theorem run_var :
    run δ (variableStatement r strict items) =
      steps (fun item => run δ (varStep r strict item)) (.normal none) items := by
  induction items with
  | nil => exact run_done _
  | cons item rest ih => rw [var_cons,steps,run_bind,ih]

inductive Completed (step : BindingItem → Effect Unit) : List BindingItem → Heap → Heap → Prop
  | empty {h : Heap} : Completed step [] h h
  | more {h mid final : Heap} {item : BindingItem} {items : List BindingItem}
      (first : step item h mid (.ok ())) (next : Completed step items mid final) :
      Completed step (item :: items) h final

variable {step : BindingItem → Effect Unit} {result value : α} {error : Abrupt}

theorem steps_normal :
    steps step result items h final (.ok value) ↔ value = result ∧ Completed step items h final := by
  induction items generalizing h with
  | nil =>
    simp only [steps,success,Except.ok.injEq]
    exact ⟨fun ⟨eq,v⟩ => ⟨v,eq ▸ .empty⟩,fun ⟨v,c⟩ => by cases c; exact ⟨rfl,v⟩⟩
  | cons item items ih =>
    rw [steps,followed_ok]
    constructor
    · rintro ⟨mid,⟨⟩,first,rest⟩
      obtain ⟨v,tail⟩ := ih.mp rest
      exact ⟨v,.more first tail⟩
    · rintro ⟨v,c⟩
      cases c with
      | more first next => exact ⟨_,(),first,ih.mpr ⟨v,next⟩⟩

/-- The first failing declaration fixes the final heap. Earlier
initializations and resource registrations survive the abrupt completion.
There is no premise concerning evaluation of the suffix. -/
theorem steps_abrupt :
    steps step result items h final (.error error) ↔
      ∃ before item after mid, items = before ++ item :: after ∧
        Completed step before h mid ∧ step item mid final (.error error) := by
  induction items generalizing h with
  | nil =>
    simp only [steps,success,reduceCtorEq,and_false,false_iff]
    rintro ⟨before,item,after,_,eq,_⟩
    cases before <;> contradiction
  | cons x xs ih =>
    rw [steps,followed_error]
    constructor
    · rintro (first | ⟨mid,⟨⟩,first,later⟩)
      · exact ⟨[],x,xs,h,rfl,.empty,first⟩
      · obtain ⟨before,item,after,last,rfl,done,failure⟩ := ih.mp later
        exact ⟨x::before,item,after,last,rfl,.more first done,failure⟩
    · rintro ⟨before,item,after,mid,eq,done,failure⟩
      cases done with
      | empty => cases eq; exact .inl failure
      | more first next =>
        cases eq
        exact .inr ⟨_,(),first,ih.mpr ⟨_,_,_,mid,rfl,next,failure⟩⟩

end Ecma262.Runtime.DeclarationAudit
