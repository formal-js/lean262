module

public import Ecma262.Runtime.RegExpReplaceAudit.Match

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpReplaceAudit
open ReferenceRecords OperatorsAudit
open RegExpSymbolFn (collect matchedString advanceEmpty readIndex)
open SubstitutionAudit (str)
open CallAudit (followed_assoc)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {obj : ObjectId}
    {unicode global : Bool}

def matchText (δ : Dispatch) (r : Realm) (result : ObjectId) : Effect JSString :=
  followed (readKey δ result (key "0")) (str δ r)

theorem run_matchText {result : ObjectId} : run δ (matchedString r result) = matchText δ r result := by
  simp only [matchText,matchedString,readKey,Runtime.get,RegExpSymbolFn.string,Bind.bind,
    run_bind,run_invoke,run_coercion]
  rfl

/-- Precisely the two code units that make a single supplementary
code point. The out-of-bounds case is important for user-defined exec. -/
def pairAt (s : JSString) (i : Nat) : Bool :=
  if h : i + 1 < s.val.length then
    decide (UTF16.lead s.val[i] ∧ UTF16.trail s.val[i+1])
  else false

theorem advance (s : JSString) (i : Nat) (unicode : Bool) :
    RegExp.advanceStringIndex s i unicode =
      if unicode && pairAt s i then i + 2 else i + 1 := by
  cases unicode
  · simp [RegExp.advanceStringIndex]
  · by_cases bound : i + 1 < s.val.length
    · simp only [RegExp.advanceStringIndex,pairAt,true_and,dite_eq_left bound,
        UTF16.codePointAt,List.drop_eq_getElem_cons bound,UTF16.readHead,Bool.true_and,
        decide_eq_true_eq]
      split <;> rfl
    · simp [RegExp.advanceStringIndex,pairAt,bound]

variable {s matched : JSString}

theorem advance_bound {i : Nat} (safe : i < 2^53) :
    i < RegExp.advanceStringIndex s i unicode ∧
    RegExp.advanceStringIndex s i unicode ≤ 2^53 := by
  rw [advance]
  split
  · rename_i yes
    have pair := (Bool.and_eq_true _ _).mp yes |>.2
    have := s.property
    unfold pairAt at pair
    split at pair <;> first | contradiction | omega
  · omega

def advanceIfEmpty (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString)
    (unicode : Bool) (text : JSString) : Effect Unit :=
  if text.val = [] then
    followed (readLength δ r obj (key "lastIndex")) fun i =>
      writeIndex δ obj (Number.ofInt (RegExp.advanceStringIndex s i unicode))
  else success ()

theorem run_advance :
    run δ (advanceEmpty r obj s unicode matched) =
      advanceIfEmpty δ r obj s unicode matched := by
  simp only [advanceEmpty,readIndex,advanceIfEmpty,readLength,readKey,Runtime.get,toLength,
    Bind.bind,pure,run_if,run_bind,run_invoke,run_coercion,run_done,run_set,coercion_bind,
    coercion,followed_assoc,followed_success,length_bits,List.isEmpty_iff]

/-- Step 12.c.iii. On a global match, look at "0" now only to test
emptiness. Keep the identity, even if the getter mutates that same
object. There is no attempt to save the string computed here. -/
def globalStep (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString)
    (unicode : Bool) : Effect (Option ObjectId) :=
  followed (execute δ r obj s) fun
    | none => success none
    | some result =>
      followed (matchText δ r result) fun text =>
      followed (advanceIfEmpty δ r obj s unicode text) fun _ => success (some result)

/-- Only a null result ends normal global collection. The accumulating
list is in encounter order and can have repeated identities. -/
inductive Gather (step : Effect (Option ObjectId)) : List ObjectId → Effect (List ObjectId)
  | done (last : step h f (.ok none)) : Gather step saved h f (.ok saved)
  | failed (bad : step h f (.error err)) : Gather step saved h f (.error err)
  | more (first : step h mid (.ok (some result))) (later : Gather step (saved ++ [result]) mid f out) :
      Gather step saved h f out

/-- Even a custom global exec that continually returns an object has
no finite normal result until some later invocation returns null. -/
theorem Gather.terminal {step : Effect (Option ObjectId)} {saved results : List ObjectId}
    {h f : Heap} (ran : Gather step saved h f (.ok results)) :
    ∃ extra last, results = saved ++ extra ∧ step last f (.ok none) := by
  generalize eq : (Except.ok results : Outcome (List ObjectId)) = answer at ran
  induction ran generalizing results with
  | done last =>
    cases eq
    exact ⟨[],_,by simp,last⟩
  | failed bad => cases eq
  | @more _ _ item _ _ _ _ _ ih =>
    obtain ⟨extra,last,eq,stop⟩ := ih eq
    exact ⟨item :: extra,last,by simpa only [List.append_assoc,List.singleton_append] using eq,stop⟩

private def round (r : Realm) (obj : ObjectId) (s : JSString) (global unicode : Bool)
    (rev : List ObjectId) : Program (List ObjectId ⊕ List ObjectId) := do
  let some result ← regExpExec r obj s | return .inr rev.reverse
  if !global then return .inr [result]
  advanceEmpty r obj s unicode (← matchedString r result)
  return .inl (result :: rev)

private theorem global_round (rev : List ObjectId) :
    run δ (round r obj s true unicode rev) =
      followed (globalStep δ r obj s unicode) fun
        | none => success (.inr rev.reverse)
        | some result => success (.inl (result :: rev)) := by
  simp only [round,Bind.bind,pure,run_bind,run_execute,globalStep,followed_assoc]
  apply congrArg (followed _)
  funext result
  cases result <;> simp only [Bool.not_true,Bool.false_eq_true,ite_false,run_done,
    run_bind,run_matchText,run_advance,followed_assoc,followed_success]

private theorem gather_iff {h f : Heap} {out : Outcome (List ObjectId)} {rev : List ObjectId} :
    Repeats δ h rev (round r obj s true unicode) f out ↔
      Gather (globalStep δ r obj s unicode) rev.reverse h f out := by
  constructor
  · intro steps
    refine EnvironmentRecords.iterate (fun h rev f out =>
      Gather (globalStep δ r obj s unicode) rev.reverse h f out) ?_ ?_ ?_ steps
    · intro before after prior values step
      change run δ _ _ _ _ at step
      rw [global_round,followed_ok] at step
      obtain ⟨_,_|v,first,rfl,eq⟩ := step
      · cases eq; exact .done first
      · cases eq
    · intro before after prior err step
      change run δ _ _ _ _ at step
      rw [global_round,followed_error] at step
      rcases step with failed|⟨_,_|_,_,_,bad⟩
      · exact .failed failed
      · contradiction
      · contradiction
    · intro before mid after prior next result step ih
      change run δ _ _ _ _ at step
      rw [global_round,followed_ok] at step
      obtain ⟨_,_|v,first,rfl,eq⟩ := step
      · cases eq
      · cases eq; rw [List.reverse_cons] at ih
        exact .more first ih
  · intro collected
    suffices all : ∀ {vals before after result},
        Gather (globalStep δ r obj s unicode) vals before after result →
        Repeats δ before vals.reverse (round r obj s true unicode) after result by
      simpa using all collected
    intro vals before after result proof
    induction proof with
    | done step =>
      apply Repeats.stop
      change run δ _ _ _ _
      rw [global_round,followed_ok]
      exact ⟨_,_,step,rfl,by simp⟩
    | failed step =>
      apply Repeats.abrupt
      change run δ _ _ _ _
      rw [global_round,followed_error]
      exact .inl step
    | more step _ ih =>
      rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at ih
      refine Repeats.more ?_ ih
      change run δ _ _ _ _
      rw [global_round,followed_ok]
      exact ⟨_,_,step,rfl,rfl⟩

private theorem single_round :
    run δ (round r obj s false unicode []) =
      followed (execute δ r obj s) fun result => success (.inr result.toList) := by
  simp only [round,Bind.bind,pure,run_bind,run_execute]
  apply congrArg (followed _)
  funext result
  cases result <;> exact run_done _

/-- Without g, exactly one RegExpExec, no reset and no early Get("0"). -/
theorem single :
    run δ (collect r obj s false unicode) =
      followed (execute δ r obj s) fun result => success result.toList := by
  funext h f out
  apply propext
  change Runs δ h (Program.repeatFrom [] (round r obj s false unicode)) f out ↔ _
  rw [Conventions.repeat_iff]
  constructor
  · intro proof
    cases proof with
    | stop step =>
      change run δ _ _ _ _ at step
      rw [single_round,followed_ok] at step
      obtain ⟨_,_,first,rfl,eq⟩ := step
      cases eq
      exact .inl ⟨_,_,first,rfl,rfl⟩
    | abrupt step =>
      change run δ _ _ _ _ at step
      rw [single_round,followed_error] at step
      rcases step with bad|⟨_,_,_,_,bad⟩
      · exact .inr ⟨_,bad,rfl⟩
      · contradiction
    | more step _ =>
      change run δ _ _ _ _ at step
      rw [single_round,followed_ok] at step
      obtain ⟨_,_,_,_,eq⟩ := step
      cases eq
  · rintro (⟨_,_,first,rfl,rfl⟩|⟨_,bad,rfl⟩)
    · apply Repeats.stop
      change run δ _ _ _ _
      rw [single_round,followed_ok]
      exact ⟨_,_,first,rfl,rfl⟩
    · apply Repeats.abrupt
      change run δ _ _ _ _
      rw [single_round,followed_error]
      exact .inl bad

def collection (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString)
    (global unicode : Bool) : Effect (List ObjectId) :=
  if global then
    followed (writeIndex δ obj .zero) fun _ => Gather (globalStep δ r obj s unicode) []
  else followed (execute δ r obj s) fun result => success result.toList

theorem run_collection :
    run δ (collect r obj s global unicode) = collection δ r obj s global unicode := by
  cases global
  · exact single
  · change run δ (Program.bind (set obj (key "lastIndex") (.number .zero) true)
      fun _ => Program.repeatFrom [] (round r obj s true unicode)) = _
    rw [run_bind,run_write,collection,ite_eq_left rfl]
    apply congrArg (followed _)
    funext _ h f out
    exact propext (Conventions.repeat_iff.trans gather_iff)

end Ecma262.Runtime.RegExpReplaceAudit
