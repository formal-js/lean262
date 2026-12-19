module

public import Ecma262.Runtime.ReferenceRecords.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap} {obj : ObjectId} {c : Cell}
    {name : PrivateName}

def writeSlot (o : ObjectId) (newCell : Cell) : Effect Unit := fun h final out =>
  (∃ old, h.objects o = some old) ∧ final = h.set o newCell ∧ out = .ok ()

private def Written : {α : Type} → Command α → Effect α
  | _, .write o cell => writeSlot o cell
  | _, _ => fun _ _ _ => True

private theorem written {cmd : Command α} (step : Executes δ h cmd final out) :
    Written cmd h final out := by
  cases step <;> try exact True.intro
  case write found => exact ⟨⟨_,found⟩,rfl,rfl⟩

theorem run_write (o : ObjectId) (cell : Cell) : run δ (write o cell) = writeSlot o cell := by
  funext h final out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step cmd tail => cases tail; exact written cmd
  · rintro ⟨⟨_,present⟩,rfl,rfl⟩
    exact .step (.write present) .done

def readPrivate (δ : Dispatch) (o : ObjectId) : Option PrivateElement → Effect Value
  | some (.field v) | some (.nonField (.method v)) => success v
  | some (.nonField (.accessor (some getter) _)) =>
    dispatchCall δ (.object getter) (.object o) []
  | _ => failure .typeError

def setPrivate (δ : Dispatch) (o : ObjectId) (name : PrivateName) (cell : Cell) (v : Value) :
    Option PrivateElement → Effect Unit
  | some (.field _) =>
    writeSlot o {cell with privateElements := replacePrivateField name v cell.privateElements}
  | some (.nonField (.accessor _ (some setter))) =>
    followed (dispatchCall δ (.object setter) (.object o) [v]) fun _ => success ()
  | _ => failure .typeError

theorem run_privateGet :
    run δ (privateGet obj name) =
      followed (objectSlot obj) fun cell => readPrivate δ obj (cell.privateElements.lookup name) := by
  simp only [privateGet,privateElementFind,Bind.bind,run_bind,run_read]
  congr 1
  funext cell
  rcases cell.privateElements.lookup name with _|(_|(_|⟨_|_,_⟩)) <;>
    first | exact run_raise _ | exact run_done _ | exact run_call _ _ _

theorem run_privateSet :
    run δ (privateSet obj name v) =
      followed (objectSlot obj) fun cell =>
        setPrivate δ obj name cell v (cell.privateElements.lookup name) := by
  simp only [privateSet,privateElementFind,Bind.bind,run_bind,run_read]
  congr 1
  funext cell
  rcases cell.privateElements.lookup name with _|(_|(_|⟨_,_|_⟩)) <;>
    first | exact run_raise _ | exact run_write _ _ | skip
  simp only [setPrivate,pure,run_bind,run_call,run_done]

private theorem project (p : Effect Value) (x : Operand) :
    followed (followed p (fun v => success (v,x))) (fun pair => success pair.1) = p := by
  funext h final out
  cases out with
  | ok v =>
    simp only [followed_ok,success,Except.ok.injEq]
    apply propext
    constructor
    · rintro ⟨_,_,⟨_,_,proof,rfl,rfl⟩,rfl,rfl⟩; exact proof
    · exact fun proof => ⟨_,_,⟨_,_,proof,rfl,rfl⟩,rfl,rfl⟩
  | error err => simp [followed_error,success]

theorem private_get_iff (found : h.objects obj = some c) :
    Runs δ h (getValue r (privateRef (.object obj) name recv strict)) final out ↔
      readPrivate δ obj (c.privateElements.lookup name) h final out := by
  change run δ _ _ _ _ ↔ _
  rw [run_value]
  simp only [valueOf,privateRef,get,objectFor,followed_success,run_privateGet]
  rw [project,object_at found]

theorem private_put_iff (found : h.objects obj = some c) :
    Runs δ h (putValue r (privateRef (.object obj) name recv strict) v) final out ↔
      setPrivate δ obj name c v (c.privateElements.lookup name) h final out := by
  change run δ _ _ _ _ ↔ _
  rw [run_put]
  simp only [privateRef,put,objectFor,followed_success,run_privateSet,object_at found]

theorem replace_other {xs : List (PrivateName × PrivateElement)} (different : other ≠ name) :
    (replacePrivateField name v xs).lookup other = xs.lookup other := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨m,e⟩
    by_cases equal : m = name
    · subst m
      simp [replacePrivateField,List.lookup,beq_eq_false_iff_ne.mpr different]
    · simp [replacePrivateField,List.lookup,equal,ih]

/-- A public property never participates in a private field write. A
different private name remains distinguishable even when its spelling
is identical. -/
theorem private_field (found : h.objects obj = some c)
    (field : c.privateElements.lookup name = some (.field old)) (v : Value) (δ : Dispatch)
    (r : Realm) :
    ∃ after cell,
      Runs δ h (putValue r (privateRef (.object obj) name none true) v) after (.ok ()) ∧
      after.objects obj = some cell ∧ cell.base = c.base ∧
      (∀ other, other ≠ name → cell.privateElements.lookup other = c.privateElements.lookup other) ∧
      Runs δ after (getValue r (privateRef (.object obj) name none true)) after (.ok v) := by
  let updated := {c with privateElements := replacePrivateField name v c.privateElements}
  have stored : (h.set obj updated).objects obj = some updated := by simp [Heap.set]
  refine ⟨_,_,(private_put_iff found).mpr ?_,stored,rfl,
    fun _ different => replace_other different,(private_get_iff stored).mpr ?_⟩
  · rw [field]
    exact ⟨⟨_,found⟩,rfl,rfl⟩
  · have now : updated.privateElements.lookup name = some (.field v) :=
      replace_private_reads_back _ _ _ field
    rw [now]
    exact ⟨rfl,rfl⟩

end Ecma262.Runtime.ReferenceRecords
