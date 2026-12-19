module

public import Ecma262.Runtime.SubstitutionAudit.Template

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SubstitutionAudit
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open CallAudit (followed_assoc)
open StringFn (interval matchPositions)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {δ : Dispatch} {r : Realm} {s needle : JSString} {pos : Nat}
  {template : Option JSString} {replacement : Value} {all : Bool}

def hits (s needle : JSString) (all : Bool) :=
  if all then matchPositions s needle 0 else (s.indexOf needle 0).toList

theorem hits_none : hits s needle all = [] ↔ ∀ j, ¬Occurs s needle j := by
  have miss : s.indexOf needle 0 = none ↔ ∀ j, ¬Occurs s needle j := by
    rw [absent]
    exact ⟨fun h j => h j (Nat.zero_le _),fun h j _ => h j⟩
  rw [←miss,hits]
  cases all <;> cases eq : s.indexOf needle 0
  · simp
  · simp
  · rw [ite_eq_left rfl,matchPositions,eq]; simp
  · rw [ite_eq_left rfl,matchPositions,eq]; simp

theorem single (s needle : JSString) : hits s needle false = (hits s needle true).take 1 := by
  simp only [hits,Bool.false_eq_true,ite_false,ite_true]
  rw [matchPositions]
  cases s.indexOf needle 0 <;> rfl

theorem position (mem : pos ∈ hits s needle all) :
    Occurs s needle pos ∧ Index.At (Number.ofInt pos) pos := by
  have full : pos ∈ matchPositions s needle 0 := by
    cases all
    · rw [single] at mem
      exact List.mem_of_mem_take mem
    · exact mem
  exact ((positions s needle 0).exact full).2

def insert (δ : Dispatch) (r : Realm) (s needle : JSString) (replacement : Value)
    (template : Option JSString) (pos : Nat) : Effect JSString :=
  match template with
  | some text => concatenate (units needle s pos [] text.val)
  | none =>
    followed (dispatchCall δ replacement .undefined
      [.string needle,.number (Number.ofInt pos),.string s]) fun v =>
    coercion δ (toJSString r.options v)

def rendered (xs : Units) : Effect Value :=
  followed (concatenate xs) (fun v => success (.string v))

/-- The position list is fixed before entering this relation. A
callback and its ToString see the heap left by the previous match.
An abrupt reply bypasses the append and all remaining positions. -/
def edits (δ : Dispatch) (r : Realm) (s needle : JSString) (replacement : Value)
    (template : Option JSString) : List Nat → JSString → Nat → Effect Value
  | [], result, cursor =>
    if cursor < s.val.length then rendered (result.val ++ s.val.drop cursor)
    else success (.string result)
  | pos :: rest, result, cursor =>
    followed (insert δ r s needle replacement template pos) fun part =>
    followed (concatenate (result.val ++ (s.val.drop cursor).take (pos-cursor) ++ part.val))
      fun appended => edits δ r s needle replacement template rest appended (pos + needle.val.length)

private def loop (r : Realm) (s needle : JSString) (replacement : Value)
    (template : Option JSString) (positions : List Nat) (initial : JSString) (start : Nat) :
    Program Value := do
  let mut result := initial
  let mut cursor := start
  for hit in positions do
    let preserved := interval s cursor hit
    let part ← match template with
      | some text => StringFn.getSubstitution r needle s hit [] none text
      | none => do
        let value ← call replacement .undefined [.string needle,.number (Number.ofInt hit),.string s]
        interpret (toJSString r.options value)
    result ← buildString (result.val ++ preserved.val ++ part.val)
    cursor := hit + needle.val.length
  if cursor < s.val.length then result ← buildString (result.val ++ s.val.drop cursor)
  return .string result

private theorem run_loop (positions : List Nat) (result : JSString) (cursor : Nat) :
    run δ (loop r s needle replacement template positions result cursor) =
      edits δ r s needle replacement template positions result cursor := by
  induction positions generalizing result cursor with
  | nil =>
    simp only [loop,List.forIn_nil,edits,Bind.bind,pure,run_bind,run_done,followed_success,
      run_if,rendered,joined]
  | cons pos rest ih =>
    unfold loop
    cases template <;>
      simp only [List.forIn_cons,edits,insert,Bind.bind,pure,Program.bind_assoc,run_bind,run_call,
        run_coercion,run_done,no_groups,joined,followed_assoc,followed_success]
    all_goals
      repeat' (apply congrArg (followed _); funext x)
      simpa only [loop,Bind.bind,pure,run_bind,run_done] using ih _ (pos + needle.val.length)

def applyHits (δ : Dispatch) (r : Realm) (s needle : JSString) (replacement : Value)
    (template : Option JSString) (all : Bool) : Effect Value :=
  edits δ r s needle replacement template (hits s needle all) JSString.empty 0

theorem no_match (miss : ∀ j, ¬Occurs s needle j) :
    applyHits δ r s needle replacement template all = success (.string s) := by
  rw [applyHits,hits_none.mpr miss,edits]
  split
  · simp only [rendered,JSString.empty,List.nil_append,List.drop_zero,concat_value,followed_success]
  · rename_i short
    have eq : s = JSString.empty := Subtype.ext (List.length_eq_zero_iff.mp (by omega))
    rw [eq]

def applyList (r : Realm) (s needle : JSString) (replacement : Value)
    (template : Option JSString) (all : Bool) : Program Value :=
  if (hits s needle all).isEmpty then pure (.string s)
  else loop r s needle replacement template (hits s needle all) JSString.empty 0

theorem run_list :
    run δ (applyList r s needle replacement template all) =
      applyHits δ r s needle replacement template all := by
  unfold applyList
  split
  · rename_i miss
    rw [no_match (hits_none.mp (List.isEmpty_iff.mp miss))]
    exact run_done _
  · exact run_loop _ _ _

end Ecma262.Runtime.SubstitutionAudit
