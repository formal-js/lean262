module

public import Ecma262.Runtime.RegExpReplaceAudit.Collection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpReplaceAudit
open ReferenceRecords OperatorsAudit
open RegExpSymbolFn (getCaptures callbackArgs substitute Replacement)
open SubstitutionAudit (Captures str expand)
open CallAudit (followed_assoc)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {result : ObjectId} {s matched text : JSString}
    {h f : Heap} {pos count : Nat} {caps : Captures} {groups : Value}

/-- The exact decimal spelling of each capture number. The key calculation
cannot fail or run a hook at any index reachable from LengthOfArrayLike. -/
def decimalKey (i : Nat) : Effect Key := fun h f out =>
  f = h ∧ ∃ k, out = .ok k ∧ Index.Spelling k i

theorem run_decimal {i : Nat} (safe : i < 2^53) (choice : NumericText.Choice) :
    run δ (indexKey i) = decimalKey i := by
  funext h f out
  apply propext
  simp only [run,Index.index_key_iff choice δ h f i safe out,Index.integer_iff,
    safe,and_true,decimalKey]

def capture (δ : Dispatch) (r : Realm) (result : ObjectId) (i : Nat) :
    Effect (Option JSString) :=
  followed (decimalKey i) fun k =>
  followed (readKey δ result k) fun v =>
  if v = .undefined then success none else followed (str δ r v) fun t => success (some t)

/-- Steps 15.g–15.i, with captureNumber starting at 1. Undefined occupies
its position and does not trigger a string coercion. -/
def captures (δ : Dispatch) (r : Realm) (result : ObjectId) :
    Nat → Nat → Captures → Effect Captures
  | _, 0, prior => success prior
  | i, n+1, prior =>
    followed (capture δ r result i) fun x =>
      captures δ r result (i+1) n (prior ++ [x])

theorem capture_length {i : Nat} {prior : Captures}
    (ran : captures δ r result i count prior h f (.ok caps)) :
    caps.length = prior.length + count := by
  induction count generalizing h i prior with
  | zero =>
    obtain ⟨_,eq⟩ := ran
    cases eq; rfl
  | succ n ih =>
    rw [captures,followed_ok] at ran
    obtain ⟨_,_,_,tail⟩ := ran
    rw [ih tail,List.length_append,List.length_singleton]
    omega

theorem capture_error {i : Nat} {err : Abrupt} :
    capture δ r result i h f (.error err) ↔
      ∃ k, Index.Spelling k i ∧
        (readKey δ result k h f (.error err) ∨
        ∃ mid v, readKey δ result k h mid (.ok v) ∧ v ≠ .undefined ∧ str δ r v mid f (.error err)) := by
  rw [capture,followed_error]
  constructor
  · rintro (⟨_,_,eq,_⟩ | ⟨_,k,⟨rfl,_,eq,spell⟩,bad⟩)
    · contradiction
    cases eq
    rw [followed_error] at bad
    refine ⟨k,spell,?_⟩
    rcases bad with bad | ⟨mid,v,read,bad⟩
    · exact .inl bad
    · split at bad
      · exact absurd bad.2 (by simp)
      · rw [followed_error] at bad
        rcases bad with bad | ⟨_,_,_,_,eq⟩
        · exact .inr ⟨mid,v,read,by assumption,bad⟩
        · contradiction
  · rintro ⟨k,spell,bad⟩
    refine .inr ⟨h,k,⟨rfl,k,rfl,spell⟩,?_⟩
    rw [followed_error]
    rcases bad with bad|⟨mid,v,read,defined,err⟩
    · exact .inl bad
    · refine .inr ⟨mid,v,read,?_⟩
      rw [ite_eq_right defined,followed_error]
      exact .inl err

private def loop (r : Realm) (result : ObjectId) (i n : Nat) (rev : Captures) : Program Captures := do
  let mut rev := rev
  for j in List.range' i n do
    let v ← Runtime.get result (← indexKey (j+1))
    if v = .undefined then rev := none :: rev
    else rev := some (← RegExpSymbolFn.string r v) :: rev
  return rev.reverse

private theorem run_numbers (i n : Nat) (rev : Captures) (safe : i+n < 2^53) :
    run δ (loop r result i n rev) = captures δ r result (i+1) n rev.reverse := by
  induction n generalizing i rev with
  | zero =>
    simp only [loop,List.range'_zero,List.forIn_nil,captures,Bind.bind,pure,run_bind,
      run_done,followed_success]
  | succ n ih =>
    have key := run_decimal (δ := δ) (i := i+1) (by omega) r.options.roundUp
    unfold loop
    simp only [List.range'_succ,List.forIn_cons,Bind.bind,pure,Program.bind_assoc,run_bind,
      key,Runtime.get,run_invoke,captures,capture,readKey,followed_assoc]
    apply congrArg (followed _)
    funext k
    apply congrArg (followed _)
    funext v
    split
    · simp only [run_done,followed_success]
      simpa only [loop,Bind.bind,pure,Runtime.get,run_bind,run_done,List.reverse_cons] using
        ih (i+1) (none :: rev) (by omega)
    · simp only [RegExpSymbolFn.string,run_bind,run_done,followed_assoc,followed_success,
        run_coercion,str]
      apply congrArg (followed _)
      funext t
      simpa only [loop,Bind.bind,pure,Runtime.get,run_bind,run_done,List.reverse_cons,
        RegExpSymbolFn.string,run_coercion] using ih (i+1) (some t :: rev) (by omega)

theorem run_captures (safe : count < 2^53) :
    run δ (getCaptures r result count) = captures δ r result 1 count [] := by
  unfold getCaptures
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  exact run_numbers 0 count [] (by omega)

def callbackValues (matched s : JSString) (pos : Nat) (captures : Captures)
    (groups : Value) : List Value :=
  .string matched :: (captures.map (fun
    | none => .undefined
    | some text => .string text) ++
    [.number (Number.ofInt pos),.string s] ++ if groups = .undefined then [] else [groups])

theorem callback_values :
    callbackArgs matched s pos caps groups = callbackValues matched s pos caps groups := by
  have vals : caps.map (fun x => (x.map Value.string).getD .undefined) =
      caps.map (fun | none => Value.undefined | some t => .string t) := by
    apply List.map_congr_left
    intro v _
    cases v <;> rfl
  rw [callbackArgs,vals]
  rfl

theorem position_bound (s : JSString) (index : Extended) :
    index.clamp s.val.length ≤ s.val.length ∧
    Index.At (Number.ofInt (index.clamp s.val.length)) (index.clamp s.val.length) := by
  have bound := StringFn.clamp_le index s.val.length
  exact ⟨bound,Index.at_ofInt _ (Nat.lt_of_le_of_lt bound s.property)⟩

/-- Steps 15.k–15.l. The callback receives the groups value verbatim.
Only the template path performs ToObject, even for a literal template. -/
def substitution (δ : Dispatch) (r : Realm) (repl : Replacement) (matched s : JSString)
    (pos : Nat) (caps : Captures) (groups : Value) : Effect JSString :=
  match repl with
  | .callback fn =>
    followed (dispatchCall δ fn .undefined (callbackValues matched s pos caps groups)) (str δ r)
  | .template text =>
    if groups = .undefined then expand δ r matched s pos caps none JSString.empty text.val
    else followed (objectFor r groups) fun named =>
      expand δ r matched s pos caps (some named) JSString.empty text.val

theorem run_substitute {repl : Replacement} :
    run δ (substitute r repl matched s pos caps groups) =
      substitution δ r repl matched s pos caps groups := by
  cases repl
  · simp only [substitute,substitution,Bind.bind,pure,run_bind,run_if,run_done,run_object,
      SubstitutionAudit.run_substitution]
    split <;> simp only [followed_success]
  · simp only [substitute,substitution,RegExpSymbolFn.string,Bind.bind,run_bind,run_call,
      run_coercion,callback_values]
    rfl

/-- Repeated use of the same name issues two separate Get + ToString
operations in order, after the single read of the groups property. -/
theorem repeated_name {obj : ObjectId} {name : JSString}
    (free : 62 ∉ name.val)
    (twice : text.val = SubstitutionAudit.angle name (SubstitutionAudit.angle name [])) :
    run δ (substitute r (.template text) matched s pos caps (.object obj)) =
      followed (SubstitutionAudit.group δ r obj name) fun first =>
      followed (SubstitutionAudit.group δ r obj name) fun second =>
        TemplateAudit.concatenate (first.val ++ second.val) := by
  rw [run_substitute,substitution,ite_eq_right (by simp),objectFor,
    followed_success,←SubstitutionAudit.run_substitution]
  exact SubstitutionAudit.twice free twice

end Ecma262.Runtime.RegExpReplaceAudit
