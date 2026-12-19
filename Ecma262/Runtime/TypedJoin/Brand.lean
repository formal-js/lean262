module

public import Ecma262.Runtime.TypedJoin.Shape

@[expose] public section

namespace Ecma262.Runtime.TypedJoin
open StandardObjects ReferenceRecords WeakConstructors TypedConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h mid z : Heap} {o fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv sep : Value} {args : List Value} {k : Key} {label name : JSString}
  {op : TypedMethod} {sem : Effect Value} {c backing : Cell}
  {v : TypedArraySlots} {w : TypedWitness} {b : BufferSlots} {n i : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy

/-- Read the typed-array slot of the receiver without looking up
properties or consulting the backing buffer. -/
def inspect (recv : Value) (absent : Effect Value)
    (present : ObjectId → TypedArraySlots → Effect Value) : Effect Value :=
  match recv with
  | .object obj => followed (objectSlot obj) fun c =>
    match c.typedArray with
    | some v => present obj v
    | none => absent
  | _ => absent

theorem inspected (found : h.objects o = some c) (absent : Effect Value)
    (present : ObjectId → TypedArraySlots → Effect Value) :
    inspect (.object o) absent present h z out ↔
      (match c.typedArray with | some v => present o v | none => absent) h z out := by
  rw [inspect,followed]
  constructor
  · rintro (⟨_,_,⟨_,see,rfl,eq⟩,tail⟩ | ⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    cases see.symm.trans found
    exact tail
  · exact fun tail => .inl ⟨h,c,⟨_,found,rfl,rfl⟩,tail⟩

/-- A typed-array name slot may predate attachment. At that point
[[ViewedArrayBuffer]] is present with the value undefined. -/
def bufferOf (c : Cell) : Effect Value :=
  match c.typedArray with
  | some v => success (.object v.buffer)
  | none =>
    if c.pendingTyped.isSome || c.undefinedSlots.contains "TypedArrayName" then success .undefined
    else ReferenceRecords.failure .typeError

def buffer : Value → Effect Value
  | .object obj => followed (objectSlot obj) bufferOf
  | _ => ReferenceRecords.failure .typeError

theorem buffer_at (found : h.objects o = some c) :
    buffer (.object o) h z out ↔ bufferOf c h z out := by
  rw [buffer,followed]
  constructor
  · rintro (⟨_,_,⟨_,see,rfl,eq⟩,tail⟩ | ⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    cases see.symm.trans found
    exact tail
  · exact fun tail => .inl ⟨h,c,⟨_,found,rfl,rfl⟩,tail⟩

/-- [[TypedArrayName]] is initialized before the backing store. A
completed view supplies the name even if its buffer is detached. -/
def brand (c : Cell) : Value :=
  match c.typedArray with
  | some v => .string (typedArrayName v.element)
  | none => match c.pendingTyped with
    | some e => .string (typedArrayName e)
    | none => .undefined

def tag : Value → Effect Value
  | .object obj => followed (objectSlot obj) fun c => success (brand c)
  | _ => success .undefined

theorem tagged (found : h.objects o = some c) :
    tag (.object o) h z out ↔ z = h ∧ out = .ok (brand c) := by
  simp [tag,followed,objectSlot,found,success]
  grind

theorem run_buffer : run δ (TypedFn.buffer recv) = buffer recv := by
  cases recv <;> simp only [TypedFn.buffer,requireObject,Bind.bind,run_bind,run_raise,
    run_done,followed_failure,followed_success,buffer,run_read]
  apply congrArg (followed _)
  funext c
  unfold bufferOf
  cases c.typedArray <;> simp only [run_if,pure,run_done,run_raise]

theorem run_tag : run δ (TypedFn.tag recv) = tag recv := by
  cases recv <;> simp only [TypedFn.tag,Bind.bind,pure,run_done,run_bind,run_read,tag]
  apply congrArg (followed _)
  funext c
  unfold brand
  cases c.typedArray <;> cases c.pendingTyped <;> simp only [run_done]

theorem public_buffer (ins : Abstract r h) (recv : Value) :
    ∃ fn name, name.val = getterName (lit "buffer") ∧
      Getter r h (key "buffer") name .buffer fn ∧
      ∀ z out, Runs dispatch h (access r (key "buffer") recv) z out ↔
        ArrayPublic.observe r fn (buffer recv) h z out :=
  getter (label := lit "buffer") (op := .buffer) ins (by decide) run_buffer

theorem public_tag (ins : Abstract r h) (recv : Value) :
    ∃ fn, Getter r h (.sym r.tagSymbol) (lit "get [Symbol.toStringTag]") .tag fn ∧
      ∀ z out, Runs dispatch h (access r (.sym r.tagSymbol) recv) z out ↔
        ArrayPublic.observe r fn (tag recv) h z out := by
  obtain ⟨fn,desc,entry⟩ := ins.tag
  have link : Getter r h (.sym r.tagSymbol) (lit "get [Symbol.toStringTag]") .tag fn :=
    ⟨desc,entry⟩
  exact ⟨_,link,fun _ _ => observed ins link run_tag⟩

theorem installed_success {value : Value}
    (body : ∀ last res, sem (enter h r fn) last res ↔
      last = enter h r fn ∧ res = .ok value) :
    ArrayPublic.observe r fn sem h z out ↔ z = h ∧ out = .ok value := by
  cases out with
  | ok x =>
    simp only [ArrayPublic.observe,body]
    constructor
    · rintro ⟨_,⟨rfl,eq⟩,rfl⟩
      exact ⟨rfl,eq⟩
    · rintro ⟨rfl,eq⟩
      exact ⟨_,⟨rfl,eq⟩,rfl⟩
  | error e => simp [ArrayPublic.observe,body]

/-- Both getters return the original slots even on detached and
out-of-bounds views. Neither accessor emits a shared memory event. -/
theorem identity (ins : Abstract r h) (found : h.objects o = some c)
    (slot : c.typedArray = some v) :
    (Runs dispatch h (access r (key "buffer") (.object o)) z out ↔
      z = h ∧ out = .ok (.object v.buffer)) ∧
    (Runs dispatch h (access r (.sym r.tagSymbol) (.object o)) z out ↔
      z = h ∧ out = .ok (.string (typedArrayName v.element))) := by
  obtain ⟨f,_,_,_,getBuffer⟩ := public_buffer (base := base) (opts := opts) (host := host)
    (policy := policy) ins (.object o)
  obtain ⟨g,_,getTag⟩ := public_tag (base := base) (opts := opts) (host := host)
    (policy := policy) ins (.object o)
  rw [getBuffer,getTag]
  constructor
  · apply installed_success
    intro last res
    rw [buffer_at (h := enter h r f) found,bufferOf,slot]
    rfl
  · apply installed_success
    intro last res
    rw [tagged (h := enter h r g) found,brand,slot]

theorem unbranded_tag (ins : Abstract r h) (found : h.objects o = some c)
    (slot : c.typedArray = none) (pending : c.pendingTyped = none) :
    Runs dispatch h (access r (.sym r.tagSymbol) (.object o)) z out ↔
      z = h ∧ out = .ok .undefined := by
  obtain ⟨g,_,getTag⟩ := public_tag (base := base) (opts := opts) (host := host)
    (policy := policy) ins (.object o)
  rw [getTag]
  apply installed_success
  intro last res
  rw [tagged (h := enter h r g) found,brand,slot,pending]

theorem pending_buffer (ins : Abstract r h) (found : h.objects o = some c)
    (slot : c.typedArray = none)
    (pending : c.pendingTyped.isSome = true ∨ c.undefinedSlots.contains "TypedArrayName" = true) :
    Runs dispatch h (access r (key "buffer") (.object o)) z out ↔
      z = h ∧ out = .ok .undefined := by
  obtain ⟨f,_,_,_,getBuffer⟩ := public_buffer (base := base) (opts := opts) (host := host)
    (policy := policy) ins (.object o)
  rw [getBuffer]
  apply installed_success
  intro last res
  rw [buffer_at (h := enter h r f) found,bufferOf,slot]
  simp only [Bool.or_eq_true,pending,ite_true]
  rfl

theorem pending_tag {e : Buffer.Element} (ins : Abstract r h) (found : h.objects o = some c)
    (slot : c.typedArray = none) (pending : c.pendingTyped = some e) :
    Runs dispatch h (access r (.sym r.tagSymbol) (.object o)) z out ↔
      z = h ∧ out = .ok (.string (typedArrayName e)) := by
  obtain ⟨g,_,getTag⟩ := public_tag (base := base) (opts := opts) (host := host)
    (policy := policy) ins (.object o)
  rw [getTag]
  apply installed_success
  intro last res
  rw [tagged (h := enter h r g) found,brand,slot,pending]

end Ecma262.Runtime.TypedJoin
