module

public import Ecma262.Runtime.TypedJoin.Brand

@[expose] public section

namespace Ecma262.Runtime.TypedJoin
open StandardObjects ReferenceRecords WeakConstructors TypedConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h mid z : Heap} {o fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv sep : Value} {args : List Value} {k : Key}
   {sem : Effect Value} {c backing : Cell}
  {v : TypedArraySlots} {w : TypedWitness} {b : BufferSlots} {n i : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy

inductive Metric
  | length | byteLength | byteOffset

def Metric.label : Metric → JSString
  | .length => lit "length"
  | .byteLength => lit "byteLength"
  | .byteOffset => lit "byteOffset"

def Metric.op : Metric → TypedMethod
  | .length => .length
  | .byteLength => .byteLength
  | .byteOffset => .byteOffset

def Metric.read : Metric → TypedWitness → Nat
  | .length => TypedWitness.length
  | .byteLength => TypedWitness.byteLength
  | .byteOffset => fun w => w.view.byteOffset

def Metric.value (field : Metric) (w : TypedWitness) : Value :=
  if w.outOfBounds then .number .zero else ArrayFn.number (field.read w)

/-- Brand first, then sample in seq-cst order. An invalid view yields
positive zero, including when its stored byte offset was nonzero. -/
def measure (δ : Dispatch) (recv : Value) (field : Metric) :=
  inspect recv (ReferenceRecords.failure .typeError) fun obj _ =>
    followed (run δ (makeTypedArrayWithBufferWitnessRecord obj .sc)) fun w =>
      success (field.value w)

theorem run_measure (field : Metric) :
    run δ (TypedFn.measure recv field.read) = measure δ recv field := by
  cases recv <;> simp only [TypedFn.measure,requireObject,Bind.bind,pure,run_bind,run_raise,
    run_done,followed_failure,followed_success,measure,inspect]
  simp only [typedArraySlots,Bind.bind,pure,run_bind,run_read,CallAudit.followed_assoc]
  apply congrArg (followed _)
  funext c
  cases c.typedArray with
  | none => simp only [run_raise,followed_failure]
  | some v =>
    simp only [run_done,followed_success]
    apply congrArg (followed _)
    funext w
    unfold Metric.value
    split <;> exact run_done _

theorem public_measure (ins : Abstract r h) (recv : Value) (field : Metric) :
    ∃ fn name, name.val = getterName field.label ∧ Getter r h (.str field.label) name field.op fn ∧
      ∀ z out, Runs dispatch h (access r (.str field.label) recv) z out ↔
        ArrayPublic.observe r fn (measure dispatch recv field) h z out := by
  apply getter (op := field.op) ins
  · cases field <;> decide
  · have code : typedMethod r field.op recv [] = TypedFn.measure recv field.read := by
      cases field <;> rfl
    rw [code,run_measure]

theorem measured (found : h.objects o = some c) (slot : c.typedArray = some v) (field : Metric) :
    measure δ (.object o) field h z (.ok recv) ↔
      ∃ w, Runs δ h (makeTypedArrayWithBufferWitnessRecord o .sc) z (.ok w) ∧ recv = field.value w := by
  rw [measure,inspected found,slot]
  simp only [followed_ok,run,success,Except.ok.injEq]
  constructor
  · rintro ⟨_,w,read,rfl,rfl⟩
    exact ⟨_,read,rfl⟩
  · rintro ⟨w,read,rfl⟩
    exact ⟨_,_,read,rfl,rfl⟩

theorem absent (found : h.objects o = some c) (unbranded : c.typedArray = none)
    (noPending : c.pendingTyped = none) (unnamed : c.undefinedSlots.contains "TypedArrayName" = false)
    (field : Metric) :
    (measure δ (.object o) field h z out ↔ z = h ∧ out = .error (.fault .typeError)) ∧
    (buffer (.object o) h z out ↔ z = h ∧ out = .error (.fault .typeError)) := by
  rw [measure,buffer_at found,bufferOf,inspected found,unbranded,noPending,unnamed]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem primitive (bare : ∀ o, recv ≠ .object o) (field : Metric) :
    measure δ recv field = ReferenceRecords.failure .typeError ∧
      buffer recv = ReferenceRecords.failure .typeError ∧ tag recv = success .undefined := by
  cases recv <;> first | exact ⟨rfl,rfl,rfl⟩ | exact False.elim (bare _ rfl)

theorem invalid (bad : w.outOfBounds = true) (field : Metric) :
    field.value w = .number .zero := by rw [Metric.value,bad,ite_eq_left rfl]

theorem valid (ok : Fits w) :
    Metric.length.value w = ArrayFn.number w.length ∧
    Metric.byteLength.value w = ArrayFn.number w.byteLength ∧
    Metric.byteOffset.value w = ArrayFn.number w.view.byteOffset := by
  simp [Metric.value,fits.mpr ok,Metric.read]

end Ecma262.Runtime.TypedJoin
