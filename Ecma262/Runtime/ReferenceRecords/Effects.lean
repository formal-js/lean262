module

public import Ecma262.Runtime.EnvironmentRecords
public import Ecma262.Runtime.Expression

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ReferenceRecords

/-- A relation retaining the initial heap, final heap and completion.
Sequencing uses the first final heap, bypassing the second relation on
any abrupt completion. -/
abbrev Effect (α : Type) := Heap → Heap → Outcome α → Prop

def run (δ : Dispatch) (p : Program α) : Effect α := fun h final out => Runs δ h p final out

def success (x : α) : Effect α := fun h final out => final = h ∧ out = .ok x

def failure (e : Fault) : Effect α := fun h final out => final = h ∧ out = .error (.fault e)

def unavailable : Effect α := fun _ _ _ => False

def followed (p : Effect α) (next : α → Effect β) : Effect β := fun h final out =>
  (∃ mid x, p h mid (.ok x) ∧ next x mid final out) ∨
    ∃ err, p h final (.error err) ∧ out = .error err

def method (δ : Dispatch) (o : ObjectId) (m : Method α) : Effect α := fun h final out =>
  ∃ cell body, h.objects o = some cell ∧ δ.body h.contexts o cell m = some body ∧
    Runs δ h body final out

def objectSlot (o : ObjectId) : Effect Cell := fun h final out =>
  ∃ c, h.objects o = some c ∧ final = h ∧ out = .ok c

def allocate (cell : Cell) : Effect ObjectId := fun h final out =>
  ∃ o, h.objects o = none ∧ final = h.set o cell ∧ out = .ok o

variable {δ : Dispatch} {h final : Heap} {p : Effect α} {k : α → Effect β}

theorem followed_ok :
    followed p k h final (.ok v) ↔ ∃ mid x, p h mid (.ok x) ∧ k x mid final (.ok v) := by
  simp [followed]

theorem followed_error : followed p k h final (.error err) ↔
    p h final (.error err) ∨ ∃ mid x, p h mid (.ok x) ∧ k x mid final (.error err) := by
  simp [followed,or_comm]

theorem followed_success (x : α) (k : α → Effect β) : followed (success x) k = k x := by
  funext h final out
  simp [followed,success]; grind

theorem followed_failure (fault : Fault) (k : α → Effect β) :
    followed (failure fault) k = failure fault := by
  funext h final out
  simp [followed,failure]; grind

theorem run_bind (p : Program α) (k : α → Program β) :
    run δ (Program.bind p k) = followed (run δ p) (fun x => run δ (k x)) := by
  funext h final out
  exact propext Conventions.question_iff

theorem run_done (x : α) : run δ (.done x) = success x := by
  funext h final out
  exact propext EnvironmentRecords.finish_iff

theorem run_raise (f : Fault) : run δ (Program.raise f : Program α) = failure f := by
  funext h final out
  exact propext EnvironmentRecords.finish_iff

theorem run_missing : run δ (required none : Program α) = unavailable := by
  funext h final out
  exact propext (iff_false_intro EnvironmentRecords.no_required)

theorem run_invoke (o : ObjectId) (m : Method α) : run δ (invoke o m) = method δ o m := by
  funext h final out
  exact propext Conventions.method_iff

theorem run_read (o : ObjectId) : run δ (read o) = objectSlot o := by
  funext h final out
  apply propext
  refine ⟨fun proof => EnvironmentRecords.issued proof,?_⟩
  rintro ⟨_,slot,rfl,rfl⟩
  exact .step (.read slot) .done

private def Allocation : {α : Type} → Command α → Effect α
  | _, .newObject cell => allocate cell
  | _, _ => fun _ _ _ => True

private theorem allocation {cmd : Command α} (step : Executes δ h cmd final out) :
    Allocation cmd h final out := by
  cases step <;> try exact True.intro
  case alloc fresh => exact ⟨_,fresh,rfl,rfl⟩

theorem run_alloc (cell : Cell) : run δ (alloc cell) = allocate cell := by
  funext h final out
  apply propext
  constructor
  · intro proof
    cases proof with
    | step cmd tail => cases tail; exact allocation cmd
  · rintro ⟨_,free,rfl,rfl⟩
    exact .step (.alloc free) .done

/-- A freshly boxed primitive is used as the target of the internal
method. It does not replace the original primitive as the receiver. -/
def wrapper (proto : ObjectId) (box : Box) : Effect ObjectId :=
  allocate {base := Ordinary.create (some proto), primitive := some box}

def objectFor (r : Realm) : Value → Effect ObjectId
  | .undefined | .null => failure .typeError
  | .object o => success o
  | .string s =>
    let len : Property := ⟨.data (.number (Number.ofInt s.val.length)) false,false,false⟩
    allocate {base := (Ordinary.create (some r.stringProto)).put lengthKey len,flavor := .string s}
  | .number x => wrapper r.numberProto (.number x)
  | .bigint z => wrapper r.bigintProto (.bigint z)
  | .boolean b => wrapper r.booleanProto (.boolean b)
  | .symbol s => wrapper r.symbolProto (.symbol s)

theorem run_object (r : Realm) (base : Value) : run δ (toObject r base) = objectFor r base := by
  cases base <;> first | exact run_raise _ | exact run_done _ | exact run_alloc _

/-- ToPropertyKey is needed only until [[ReferencedName]] is already
a property key. Its conversion can call arbitrary user code. -/
def convert (δ : Dispatch) (r : Realm) : Value → Effect Key
  | .string s => success (.str s)
  | .symbol s => success (.sym s)
  | raw => run δ (interpret (toPropertyKey r.options raw))

theorem run_key (r : Realm) (raw : Value) :
    run δ (referenceKey r raw) = convert δ r raw := by
  cases raw <;> first | rfl | exact run_done _

theorem normalized (δ : Dispatch) (r : Realm) (key : Key) :
    convert δ r (keyValue key) = success key := by cases key <;> rfl

theorem followed_congr {α β : Type} {p : Effect α} {k k' : α → Effect β}
    (same : ∀ x {a b}, p a b (.ok x) → k x = k' x) : followed p k = followed p k' := by
  funext start last out
  apply propext
  apply or_congr _ Iff.rfl
  exact ⟨fun ⟨mid,x,ok,ran⟩ => ⟨mid,x,ok,same x ok ▸ ran⟩,
         fun ⟨mid,x,ok,ran⟩ => ⟨mid,x,ok,(same x ok).symm ▸ ran⟩⟩

theorem followed_success_unit (p : Effect Unit) : followed p (fun _ => success ()) = p := by
  funext h z out
  apply propext
  cases out with
  | ok u => cases u; simp [followed_ok,success]; exact ⟨fun ⟨_,hp⟩ => hp,fun hp => ⟨(),hp⟩⟩
  | error e => simp [followed_error,success]

theorem followed_followed {α β γ : Type} (p : Effect α) (k : α → Effect β) (f : β → Effect γ) :
    followed (followed p k) f = followed p (fun x => followed (k x) f) := by
  funext h final out
  apply propext
  constructor
  · rintro (⟨_,_,step,stop⟩|⟨_,bad,rfl⟩)
    · obtain ⟨_,_,first,next⟩ := followed_ok.mp step
      exact .inl ⟨_,_,first,.inl ⟨_,_,next,stop⟩⟩
    · rcases followed_error.mp bad with first|⟨_,_,first,next⟩
      · exact .inr ⟨_,first,rfl⟩
      · exact .inl ⟨_,_,first,.inr ⟨_,next,rfl⟩⟩
  · rintro (⟨_,_,first,(⟨_,_,next,last⟩|⟨_,next,rfl⟩)⟩|⟨_,first,rfl⟩)
    · exact .inl ⟨_,_,followed_ok.mpr ⟨_,_,first,next⟩,last⟩
    · exact .inr ⟨_,followed_error.mpr (.inr ⟨_,_,first,next⟩),rfl⟩
    · exact .inr ⟨_,followed_error.mpr (.inl first),rfl⟩

theorem followed_unavailable {α β : Type} (f : α → Effect β) :
    followed unavailable f = unavailable := by
  funext h final out
  simp [followed,unavailable]

theorem followed_of_success {h : Heap} {α β : Type} {p : Effect α} {value : α}
    (det : p h = success value h) (next : α → Effect β) :
    followed p next h = next value h := by
  funext f out
  rw [← followed_success value next]
  simp only [followed,det]

end Ecma262.Runtime.ReferenceRecords
