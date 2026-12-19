module

public import Ecma262.Runtime.SubstitutionAudit
public import Ecma262.Runtime.RegExpSymbols

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpReplaceAudit
open ReferenceRecords OperatorsAudit
open CallAudit (followed_assoc)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {obj : ObjectId} {s : JSString}

/-- Finite observations of a repeat loop. A failed assertion supplies no
step. Exceptions retain the heap at the point of failure. -/
inductive Loop (step : σ → Effect (σ ⊕ α)) : σ → Effect α
  | stop (last : step acc h f (.ok (.inr result))) : Loop step acc h f (.ok result)
  | fail (last : step acc h f (.error err)) : Loop step acc h f (.error err)
  | next (first : step acc h mid (.ok (.inl more))) (rest : Loop step more mid f out) :
      Loop step acc h f out

theorem run_loop (initial : σ) (f : σ → Program (σ ⊕ α)) :
    run δ (Program.repeatFrom initial f) = Loop (fun x => run δ (f x)) initial := by
  funext h final answer
  apply propext
  rw [run,Conventions.repeat_iff]
  constructor
  · exact EnvironmentRecords.iterate (fun h acc final answer =>
      Loop (fun x => run δ (f x)) acc h final answer)
      (fun ran => .stop ran) (fun ran => .fail ran) (fun ran rest => .next ran rest)
  · intro steps
    induction steps with
    | stop last => exact .stop last
    | fail last => exact .abrupt last
    | next first _ ih => exact .more first ih

def readKey (δ : Dispatch) (obj : ObjectId) (k : Key) :=
  method δ obj (.get k (.object obj))

def writeIndex (δ : Dispatch) (obj : ObjectId) (n : Number) : Effect Unit :=
  followed (method δ obj (.set (key "lastIndex") (.number n) (.object obj))) fun ok =>
    if ok then success () else ReferenceRecords.failure .typeError

theorem run_write {n : Number} :
    run δ (set obj (key "lastIndex") (.number n) true) = writeIndex δ obj n := by
  simp only [set,Bind.bind,run_bind,run_invoke,writeIndex]
  apply congrArg (followed _)
  funext b
  cases b
  · exact run_raise _
  · exact run_done _

theorem run_set (i : Nat) :
    run δ (setLastIndex obj i) = writeIndex δ obj (Number.ofInt i) := run_write

/-- Flatten ToLength all the way to the nonnegative mathematical integer.
In particular, infinity becomes the largest safe integer. -/
def readLength (δ : Dispatch) (r : Realm) (obj : ObjectId) (k : Key) : Effect Nat :=
  followed (readKey δ obj k) fun v =>
  followed (coercion δ (toIntegerOrInfinity r.options v)) fun extended =>
    success (extended.clamp (2^53-1))

theorem length_bound {h f : Heap} {i : Nat} {k : Key}
    (ok : readLength δ r obj k h f (.ok i)) : i < 2^53 := by
  obtain ⟨_,_,_,endStep⟩ := followed_ok.mp ok
  obtain ⟨_,j,_,_,eq⟩ := followed_ok.mp endStep
  cases eq
  exact Nat.lt_succ_of_le (StringFn.clamp_le j (2^53-1))

theorem length_bits (x : Extended) :
    (Number.ofInt (x.clamp (2^53-1))).intForBits.toNat = x.clamp (2^53-1) := by
  have exact := Index.at_ofInt (x.clamp (2^53-1)) (Nat.lt_succ_of_le
    (StringFn.clamp_le x (2^53-1)))
  exact ((Index.typed_test _ _).mp ((Index.typed_index_iff _ _).mpr exact)).2.2.2

theorem run_length {k : Key} :
    run δ (do
      let v ← Runtime.get obj k
      return (← interpret (toLength r.options v)).intForBits.toNat) =
      readLength δ r obj k := by
  simp only [readLength,readKey,Runtime.get,toLength,Bind.bind,pure,run_bind,run_invoke,
    run_coercion,run_done,coercion_bind,coercion,followed_assoc,followed_success,length_bits]

private def matchPost (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .matchPattern slots input i, out =>
    ∃ result, RegExp.matchAt slots input i = some result ∧ f = h ∧ out = .ok result
  | _, _, _ => True

private theorem matching {h f : Heap} {op : Command α} {out : Outcome α}
    (cmd : Executes δ h op f out) : matchPost h f op out := by
  cases cmd <;> try exact True.intro
  case matchPattern matched => exact ⟨_,matched,rfl,rfl⟩

def attempt (slots : RegExp.Slots) (s : JSString) (i : Nat) :
    Effect (Option RegExp.MatchResult) :=
  fun h f out => ∃ result, RegExp.matchAt slots s i = some result ∧ f = h ∧ out = .ok result

theorem run_attempt {slots : RegExp.Slots} {i : Nat} :
    run δ (Program.issue (.matchPattern slots s i)) = attempt slots s i := by
  funext h f out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step cmd tail => cases tail; exact matching cmd
  · rintro ⟨_,result,rfl,rfl⟩
    exact .step (.matchPattern result) .done

abbrev needsIndex (slots : RegExp.Slots) : Bool :=
  slots.flags.val.contains 103 || slots.flags.val.contains 121

/-- A failed sticky attempt resets lastIndex. A failed non-sticky attempt
advances using the internal flags, independent of the public flags getter.
The actual result-array algorithm runs after any required lastIndex write. -/
def search (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString)
    (slots : RegExp.Slots) (i : Nat) : Effect (Nat ⊕ Option ObjectId) :=
  if i > s.val.length then
    followed (if needsIndex slots then writeIndex δ obj (Number.ofInt 0) else success ())
      fun _ => success (.inr none)
  else followed (attempt slots s i) fun
    | none =>
      if slots.flags.val.contains 121 then
        followed (writeIndex δ obj (Number.ofInt 0)) fun _ => success (.inr none)
      else success (.inl (RegExp.advanceStringIndex s i
        (RegExp.hasEitherUnicodeFlag (RegExp.modeOf slots.flags))))
    | some result =>
      followed (if needsIndex slots then writeIndex δ obj (Number.ofInt result.stop)
        else success ()) fun _ =>
      followed (run δ (regExpResultArray r s (slots.start s i) result slots.pattern
        (slots.flags.val.contains 100))) fun array => success (.inr (some array))

def intrinsic (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString) :
    Effect (Option ObjectId) :=
  followed (readLength δ r obj (key "lastIndex")) fun index =>
  followed (objectSlot obj) fun cell => fun h f out =>
  ∃ slots, cell.regExp = some slots ∧
    Loop (search δ r obj s slots) (if needsIndex slots then index else 0) h f out

private theorem resolve {slot : Option α} {k : α → Effect β} :
    followed (run δ (required slot)) k = fun h f out =>
      ∃ x, slot = some x ∧ k x h f out := by
  funext h f out
  apply propext
  constructor
  · rintro (⟨_,_,first,next⟩|⟨_,bad,_⟩)
    · obtain ⟨x,eq,rfl,ok⟩ := EnvironmentRecords.issued first
      cases ok
      exact ⟨_,eq,next⟩
    · obtain ⟨_,_,_,impossible⟩ := EnvironmentRecords.issued bad
      contradiction
  · rintro ⟨_,rfl,next⟩
    exact .inl ⟨_,_,.step .resolve .done,next⟩

theorem run_intrinsic : run δ (regExpBuiltinExec r obj s) = intrinsic δ r obj s := by
  simp only [regExpBuiltinExec,intrinsic,readLength,readKey,Runtime.get,toLength,Bind.bind,
    pure,resolve,run_bind,run_invoke,run_read,run_coercion,coercion_bind,coercion,
    followed_assoc,followed_success,length_bits,run_loop]
  apply congrArg (followed _)
  funext v
  apply congrArg (followed _)
  funext index
  apply congrArg (followed _)
  funext cell h f out
  apply congrArg Exists
  funext slots
  apply congrArg (And _)
  apply congrArg (fun step => Loop step (if needsIndex slots then index.clamp (2^53-1) else 0) h f out)
  funext i
  simp only [search,needsIndex,run_if,run_bind,run_set,run_done,run_attempt]
  split
  · split <;> first | rfl | rw [followed_success]
  · apply congrArg (followed _)
    funext result
    cases result <;> simp only [run_if,run_bind,run_set,run_done] <;> try rfl
    split <;> first | rfl | rw [followed_success]

/-- RegExpExec reads exec afresh even on successive global matches. The
callable path can return any object, including one already returned. -/
def execute (δ : Dispatch) (r : Realm) (obj : ObjectId) (s : JSString) :
    Effect (Option ObjectId) :=
  followed (readKey δ obj (key "exec")) fun exec =>
  followed (slot Cell.callable exec) fun callable =>
  if callable then
    followed (dispatchCall δ exec (.object obj) [.string s]) fun
      | .null => success none
      | .object result => success (some result)
      | _ => ReferenceRecords.failure .typeError
  else followed (objectSlot obj) fun cell =>
    if cell.regExpMatcher then intrinsic δ r obj s else ReferenceRecords.failure .typeError

theorem run_execute : run δ (regExpExec r obj s) = execute δ r obj s := by
  simp only [regExpExec,requireRegExp,requireObject,execute,readKey,Runtime.get,
    Bind.bind,pure,run_bind,run_invoke,run_callable,run_call,run_if,run_done,run_raise,
    run_intrinsic,run_read,followed_success,followed_assoc]
  apply congrArg (followed _)
  funext exec
  apply congrArg (followed _)
  funext callable
  split
  · apply congrArg (followed _)
    funext result
    cases result <;> first | exact run_done _ | exact run_raise _
  · apply congrArg (followed _)
    funext cell
    split <;> simp only [followed_success,followed_failure]

end Ecma262.Runtime.RegExpReplaceAudit
