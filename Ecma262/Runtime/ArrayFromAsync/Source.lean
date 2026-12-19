module

public import Ecma262.Runtime.ArrayFromAsync.Continuation
public import Ecma262.Runtime.ArrayFrom.Base
public import Ecma262.Runtime.RegExpReplaceAudit.Captures

@[expose] public section

namespace Ecma262.Runtime.ArrayFromAsync
open ReferenceRecords
open ForOfAudit (asyncMethod run_asyncMethod fromObject)
open ArgumentAudit (iteratorFrom syncMethod run_from run_syncMethod)
open RegExpReplaceAudit (readLength run_length)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {δ : Dispatch} {items mapper recv ctor v : Value}
  {it : IteratorRecord} {h f : Heap} {o : ObjectId} {n : Nat}

def adapt (δ : Dispatch) (r : Realm) (it : IteratorRecord) : Effect IteratorRecord :=
  followed (allocate {base := Ordinary.create (some r.asyncFromSyncIteratorProto), syncIterator := some it}) (fromObject δ)

theorem run_adapt :
    run δ (createAsyncFromSyncIterator r it) = adapt δ r it := ForOfAudit.fallback it

/-- Prefer the async method. Only a normal, nullish lookup permits
fallback to the sync method. The adapter's next is read before Construct. -/
def source (δ : Dispatch) (r : Realm) (items : Value) : Effect (Option IteratorRecord) :=
  followed (asyncMethod δ r items) fun
  | some fn => followed (iteratorFrom δ items fn) fun it => success (some it)
  | none => followed (syncMethod δ r items) fun
    | some fn => followed (iteratorFrom δ items fn) fun it =>
      followed (adapt δ r it) fun adapted => success (some adapted)
    | none => success none

theorem run_source : run δ (fromAsyncSource r items) = source δ r items := by
  simp only [fromAsyncSource,source,Bind.bind,pure,run_bind,run_asyncMethod]
  apply congrArg (followed _)
  funext result
  cases result
  · simp only [run_bind,run_syncMethod]
    apply congrArg (followed _)
    funext sync
    cases sync <;> simp only [run_bind,run_from,run_adapt,run_done]
  · simp only [run_bind,run_from,run_done]

theorem source_array_like :
    source δ r items h f (.ok none) ↔
      ∃ m, asyncMethod δ r items h m (.ok none) ∧ syncMethod δ r items m f (.ok none) := by
  rw [source,followed_ok]
  constructor
  · rintro ⟨m,_|fn,got,rest⟩
    · obtain ⟨z,_|fn,lookup,more⟩ := followed_ok.mp rest
      · exact ⟨_,got,more.1.symm ▸ lookup⟩
      obtain ⟨_,_,_,tail⟩ := followed_ok.mp more
      obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp tail
      cases eq
    obtain ⟨_,_,_,_,eq⟩ := followed_ok.mp rest
    cases eq
  · rintro ⟨_,async,sync⟩
    exact ⟨_,none,async,followed_ok.mpr ⟨_,none,sync,rfl,rfl⟩⟩

theorem source_iterable :
    source δ r items h f (.ok (some it)) ↔
      (∃ m fn, asyncMethod δ r items h m (.ok (some fn)) ∧ iteratorFrom δ items fn m f (.ok it)) ∨
      (∃ m z fn last sync, asyncMethod δ r items h m (.ok none) ∧
        syncMethod δ r items m z (.ok (some fn)) ∧ iteratorFrom δ items fn z last (.ok sync) ∧
        adapt δ r sync last f (.ok it)) := by
  rw [source,followed_ok]
  constructor
  · rintro ⟨m,_|fn,got,rest⟩
    · obtain ⟨z,_|fn,lookup,more⟩ := followed_ok.mp rest
      · cases more.2
      obtain ⟨_,_,read,tail⟩ := followed_ok.mp more
      obtain ⟨_,_,wrap,rfl,eq⟩ := followed_ok.mp tail
      cases eq
      exact .inr ⟨_,_,_,_,_,got,lookup,read,wrap⟩
    obtain ⟨_,_,read,rfl,eq⟩ := followed_ok.mp rest
    cases eq
    exact .inl ⟨_,_,got,read⟩
  · rintro (⟨_,_,got,read⟩|⟨_,_,_,_,_,got,lookup,read,wrap⟩)
    · exact ⟨_,_,got,followed_ok.mpr ⟨_,_,read,rfl,rfl⟩⟩
    · exact ⟨_,none,got,followed_ok.mpr ⟨_,_,lookup,followed_ok.mpr
        ⟨_,_,read,followed_ok.mpr ⟨_,_,wrap,rfl,rfl⟩⟩⟩⟩

inductive Mode where
  | iterator (dest : ObjectId) (it : IteratorRecord)
  | arrayLike (dest input : ObjectId) (length : Nat)

def validate (mapper : Value) : Program Unit := do
  if mapper ≠ .undefined then
    unless ← isCallable mapper do return ← .raise .typeError

def prepare (r : Realm) (ctor items mapper : Value) : Program Mode := do
  validate mapper
  if let some it ← fromAsyncSource r items then
    return .iterator (← arrayFromTarget r ctor none) it
  let input ← toObject r items
  let length ← lengthOfArrayLike r input
  return .arrayLike (← arrayFromTarget r ctor (some length)) input length

def setup (δ : Dispatch) (r : Realm) (ctor items mapper : Value) : Effect Mode :=
  followed (ArrayFrom.validate mapper) fun _ =>
  followed (source δ r items) fun
  | some it => followed (ArrayFrom.target δ r ctor none) fun dest => success (.iterator dest it)
  | none => followed (ArrayPublic.receiver δ r items) fun (input,n) =>
      followed (ArrayFrom.target δ r ctor (some n)) fun dest => success (.arrayLike dest input n)

theorem run_validate : run δ (validate mapper) = ArrayFrom.validate mapper := by
  by_cases h : mapper = .undefined
  · rw [h]; exact run_done _
  simp only [validate,ArrayFrom.validate,h,ne_eq,not_false_eq_true,ite_true,ite_false,Bind.bind,
    run_bind,run_callable]
  apply congrArg (followed _)
  funext ok
  cases ok
  · exact run_raise _
  · exact run_done _

theorem run_setup : run δ (prepare r ctor items mapper) = setup δ r ctor items mapper := by
  simp only [prepare,setup,Bind.bind,pure,run_bind,run_validate,run_source]
  apply congrArg (followed _)
  funext _
  apply congrArg (followed _)
  funext mode
  cases mode
  · simp only [run_bind,run_object,show ∀ x, run δ (lengthOfArrayLike r x) = readLength δ r x lengthKey from fun _ => run_length,run_done,ArrayFrom.run_target,ArrayPublic.receiver,
      CallAudit.followed_assoc,followed_success]
  · simp only [run_bind,ArrayFrom.run_target,run_done]

end Ecma262.Runtime.ArrayFromAsync
