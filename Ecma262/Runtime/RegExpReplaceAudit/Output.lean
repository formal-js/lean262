module

public import Ecma262.Runtime.RegExpReplaceAudit.Captures

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpReplaceAudit
open ReferenceRecords OperatorsAudit
open RegExpSymbolFn (Replacement Output replaceResult finish)
open SubstitutionAudit (Captures rendered concat_ok concat_error)
open TemplateAudit (concatenate joined)
open CallAudit (followed_assoc)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {result : ObjectId} {s : JSString}
    {h mid f : Heap} {repl : Replacement} {prior next : Output} {err : Abrupt}

/-- The result object is observed after all RegExpExec calls. No invariants
on its properties are assumed, even if the initial matcher was intrinsic. -/
structure Observation where
  text : JSString
  position : Nat
  numbered : Captures
  named : Value

/-- Steps 15.a–15.j. Nat subtraction saturates at zero. -/
def observe (δ : Dispatch) (r : Realm) (s : JSString) (result : ObjectId) :
    Effect Observation :=
  followed (readLength δ r result lengthKey) fun n =>
  followed (matchText δ r result) fun matched =>
  followed (readKey δ result (key "index")) fun raw =>
  followed (coercion δ (toIntegerOrInfinity r.options raw)) fun index =>
  followed (captures δ r result 1 (n-1) []) fun numbered =>
  followed (readKey δ result (key "groups")) fun groups =>
  success ⟨matched,index.clamp s.val.length,numbered,groups⟩

theorem observed {data : Observation} (ran : observe δ r s result h f (.ok data)) :
    data.position ≤ s.val.length ∧ Index.At (Number.ofInt data.position) data.position ∧
    ∃ mid n, readLength δ r result lengthKey h mid (.ok n) ∧
      data.numbered.length = n-1 ∧ n < 2^53 := by
  obtain ⟨mid,n,length,rest⟩ := followed_ok.mp ran
  obtain ⟨_,_,_,rest⟩ := followed_ok.mp rest
  obtain ⟨_,_,_,rest⟩ := followed_ok.mp rest
  obtain ⟨_,index,_,rest⟩ := followed_ok.mp rest
  obtain ⟨_,_,got,rest⟩ := followed_ok.mp rest
  obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp rest
  cases eq
  have ok := position_bound s index
  exact ⟨ok.1,ok.2,mid,n,length,by simpa using capture_length got,length_bound length⟩

def inserted (s : JSString) (prior : Output) (data : Observation) (part : JSString) : Units :=
  prior.accumulated.val ++ (s.val.drop prior.next).take (data.position-prior.next) ++ part.val

/-- Step 15.m. An overlapping match discards only the replacement string,
not the effects of computing it. The new cursor can exceed stringLength. -/
def commit (s : JSString) (prior : Output) (data : Observation) (part : JSString) :
    Effect Output :=
  if data.position < prior.next then success prior
  else followed (concatenate (inserted s prior data part)) fun text =>
    success ⟨text,data.position + data.text.val.length⟩

theorem commit_ok {data : Observation} {part : JSString} :
    commit s prior data part h f (.ok next) ↔ f = h ∧
      (if data.position < prior.next then next = prior else
        next.accumulated.val = inserted s prior data part ∧
        next.next = data.position + data.text.val.length) := by
  rw [commit]
  split
  · simp [success]
  · constructor
    · intro ok
      obtain ⟨_,_,got,rfl,eq⟩ := followed_ok.mp ok
      cases eq
      exact ⟨(concat_ok.mp got).1,(concat_ok.mp got).2,rfl⟩
    · cases next
      rintro ⟨rfl,val,idx⟩
      dsimp only at idx
      exact .inl ⟨_,_,concat_ok.mpr ⟨rfl,val⟩,rfl,by simp [idx]⟩

theorem commit_never_throws {data : Observation} {part : JSString} :
    ¬commit s prior data part h f (.error err) := by
  rw [commit]
  split
  · simp [success]
  · rw [followed_error]
    rintro (bad|⟨_,_,_,_,eq⟩)
    · exact absurd bad concat_error
    · contradiction

/-- Overlong output is an unrepresentable String. It cannot lead to an
invented JavaScript throw, truncation, or silent skip. -/
theorem commit_exists {data : Observation} {part : JSString} :
    (∃ f answer, commit s prior data part h f answer) ↔
      data.position < prior.next ∨ (inserted s prior data part).length < 2^53 := by
  constructor
  · rintro ⟨_,err|answer,ran⟩
    · exact absurd ran commit_never_throws
    · obtain ⟨_,ok⟩ := commit_ok.mp ran
      split at ok
      · exact .inl (by assumption)
      · exact .inr (ok.1 ▸ answer.accumulated.property)
  · rintro (early|small)
    · exact ⟨h,.ok prior,commit_ok.mpr ⟨rfl,by rw [ite_eq_left early]⟩⟩
    · rw [commit]
      split
      · exact ⟨h,.ok prior,rfl,rfl⟩
      · exact ⟨h,_,.inl ⟨h,⟨_,small⟩,concat_ok.mpr ⟨rfl,rfl⟩,rfl,rfl⟩⟩

def replacementText (δ : Dispatch) (r : Realm) (s : JSString) (repl : Replacement)
    (data : Observation) :=
  substitution δ r repl data.text s data.position data.numbered data.named

def edit (δ : Dispatch) (r : Realm) (s : JSString) (repl : Replacement)
    (prior : Output) (result : ObjectId) : Effect Output :=
  followed (observe δ r s result) fun data =>
  followed (replacementText δ r s repl data) (commit s prior data)

private theorem afterLength {k l : Nat → Effect α}
    (same : ∀ n, n < 2^53 → k n = l n) :
    followed (readLength δ r result lengthKey) k =
      followed (readLength δ r result lengthKey) l := by
  funext h f out
  apply propext
  constructor <;> rintro (⟨mid,n,first,second⟩|bad)
  · rw [same _ (length_bound first)] at second
    exact .inl ⟨_,_,first,second⟩
  · exact .inr bad
  · rw [←same _ (length_bound first)] at second
    exact .inl ⟨_,_,first,second⟩
  · exact .inr bad

theorem run_edit :
    run δ (replaceResult r s repl prior result) = edit δ r s repl prior result := by
  have len : run δ (lengthOfArrayLike r result) = readLength δ r result lengthKey := run_length
  simp only [replaceResult,edit,observe,Bind.bind,pure,run_bind,len,run_matchText,run_coercion,
    Runtime.get,readKey,run_invoke,run_substitute,followed_assoc,followed_success,run_if,
    run_done,joined]
  apply afterLength
  intro n safe
  rw [run_captures (by omega : n-1 < 2^53)]
  rfl

theorem edit_error :
    Runs δ h (replaceResult r s repl prior result) f (.error err) ↔
      observe δ r s result h f (.error err) ∨
        ∃ mid data, observe δ r s result h mid (.ok data) ∧
          replacementText δ r s repl data mid f (.error err) := by
  change run δ _ _ _ _ ↔ _
  simp only [run_edit,edit,followed_error,commit_never_throws,and_false,
    exists_false,or_false]

theorem overlap {data : Observation} {part : JSString}
    (seen : observe δ r s result h mid (.ok data)) (early : data.position < prior.next)
    (ok : replacementText δ r s repl data mid f (.ok part)) :
    Runs δ h (replaceResult r s repl prior result) f (.ok prior) := by
  change run δ _ _ _ _
  rw [run_edit,edit]
  exact .inl ⟨_,_,seen,.inl ⟨_,_,ok,commit_ok.mpr ⟨rfl,by rw [ite_eq_left early]⟩⟩⟩

/-- Steps 16–17, including a cursor beyond the source length. -/
theorem run_finish :
    run δ (finish s prior) = rendered (prior.accumulated.val ++ s.val.drop prior.next) := by
  simp only [finish,Bind.bind,pure,run_if,run_done,run_bind,joined,rendered]
  split
  · rename_i eof
    rw [List.drop_eq_nil_of_le eof,List.append_nil,SubstitutionAudit.concat_value,
      followed_success]
  · rfl

def output (δ : Dispatch) (r : Realm) (s : JSString) (repl : Replacement) :
    List ObjectId → Output → Effect Value
  | [], prior => rendered (prior.accumulated.val ++ s.val.drop prior.next)
  | result :: rest, prior =>
    followed (edit δ r s repl prior result) fun next => output δ r s repl rest next

theorem run_output (results : List ObjectId) (prior : Output) :
    run δ (do
      let last ← results.foldlM (replaceResult r s repl) prior
      finish s last) = output δ r s repl results prior := by
  induction results generalizing prior with
  | nil =>
    simp only [List.foldlM_nil,Bind.bind,pure,run_bind,run_done,followed_success,
      run_finish,output]
  | cons result rest ih =>
    simp only [List.foldlM_cons,Bind.bind,Program.bind_assoc,run_bind,run_edit,output,
      run_finish] at ih ⊢
    exact congrArg (followed _) (funext ih)

end Ecma262.Runtime.RegExpReplaceAudit
