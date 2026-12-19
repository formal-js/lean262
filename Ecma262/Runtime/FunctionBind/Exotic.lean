module

public import Ecma262.Runtime.FunctionExecution
public import Ecma262.Runtime.ReferenceRecords.Effects
public import Ecma262.Runtime.StringInstances
public import Ecma262.CollectionKeys.Methods

@[expose] public section

namespace Ecma262.Runtime.FunctionBind
open ReferenceRecords

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {r : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h final : Heap} {obj target : ObjectId}
  {boundThis recv : Value} {before args : List Value} {c : Cell}
local notation "dispatch" => ecmaDispatch r opts host policy

def fresh (p : Option ObjectId) (ctor : Bool) (target : ObjectId) (boundThis : Value)
    (before : List Value) : Cell :=
  {base := Ordinary.create p, flavor := .bound target boundThis before,
   callable := true, constructor := ctor}

/-- [[GetPrototypeOf]] can execute user code. The second lookup and the
choice of a fresh identity both take place in the resulting heap. -/
def create (δ : Dispatch) (target : ObjectId) (boundThis : Value) (before : List Value) :
    Effect ObjectId :=
  followed (method δ target .getProto) fun p =>
  followed (objectSlot target) fun c =>
  allocate (fresh p c.constructor target boundThis before)

theorem run_create :
    run δ (boundFunctionCreate target boundThis before) = create δ target boundThis before := by
  simp only [boundFunctionCreate,create,Bind.bind,run_bind,run_invoke,run_read,run_alloc]
  rfl

theorem create_iff :
    Runs δ h (boundFunctionCreate target boundThis before) final out ↔
      (∃ err, method δ target .getProto h final (.error err) ∧ out = .error err) ∨
      ∃ mid p cell id, method δ target .getProto h mid (.ok p) ∧
        mid.objects target = some cell ∧ mid.objects id = none ∧
        final = mid.set id (fresh p cell.constructor target boundThis before) ∧ out = .ok id := by
  change run δ _ _ _ _ ↔ _
  rw [run_create]
  simp only [create,followed,objectSlot,allocate]
  constructor
  · rintro (⟨_,_,proto,(⟨_,_,⟨_,live,rfl,eq⟩,_,free,rfl,rfl⟩|⟨_,⟨_,_,_,bad⟩,_⟩)⟩|bad)
    · cases eq; exact .inr ⟨_,_,_,_,proto,live,free,rfl,rfl⟩
    · contradiction
    · exact .inl bad
  · rintro (bad|⟨_,_,_,_,proto,live,free,rfl,rfl⟩)
    · exact .inr bad
    · exact .inl ⟨_,_,proto,.inl ⟨_,_,⟨_,live,rfl,rfl⟩,_,free,rfl,rfl⟩⟩

/-- A binding is independent of ordinary properties subsequently added
to the exotic function. -/
structure Bound (h : Heap) (obj target : ObjectId) (boundThis : Value)
    (before : List Value) (ctor : Bool) : Prop where
  live : ∃ c, h.objects obj = some c ∧ c.flavor = .bound target boundThis before ∧
    c.typedArray = none ∧ c.callable = true ∧ c.constructor = ctor

variable {ctor : Bool} {nt : Option ObjectId}

theorem Bound.call_iff (b : Bound h obj target boundThis before ctor) :
    Runs dispatch h (call (.object obj) recv args) final out ↔
      Runs dispatch h (call (.object target) boundThis (before ++ args)) final out := by
  obtain ⟨cell,live,kind,plain,enabled,_⟩ := b.live
  change Runs _ _ (Program.bind (read obj) (fun c =>
    if c.callable then invoke obj (.call recv args) else .raise .typeError)) _ _ ↔ _
  rw [CollectionKeys.Methods.read_at live,ite_eq_left enabled]
  apply StringInstances.invoke_iff live
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,kind,plain,boundBody]

def substitute (obj target : ObjectId) (nt : Option ObjectId) : ObjectId :=
  if nt.getD obj = obj then target else nt.getD obj

theorem Bound.construct_iff (b : Bound h obj target boundThis before true) :
    Runs dispatch h (construct obj args nt) final out ↔
      Runs dispatch h (construct target (before ++ args) (some (substitute obj target nt))) final out := by
  obtain ⟨cell,live,kind,plain,_,ctor⟩ := b.live
  apply StringInstances.invoke_iff live
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,kind,plain,boundBody,ctor,substitute]

theorem Bound.no_construct (b : Bound h obj target boundThis before false) :
    ¬ Runs dispatch h (construct obj args nt) final out := by
  obtain ⟨cell,live,kind,plain,_,ctor⟩ := b.live
  unfold construct
  rw [Conventions.method_iff]
  rintro ⟨_,_,found,route,_⟩
  rw [live] at found; cases found
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,kind,plain,boundBody,ctor] at route

/-- Each wrapper prepends its own arguments. The innermost bound this
wins. Each constructor sees the result of the preceding substitution. -/
inductive Chain (h : Heap) : ObjectId → Value → List Value → Option ObjectId →
    ObjectId → Value → List Value → Option ObjectId → Bool → Prop where
  | one {obj target : ObjectId} {boundThis recv : Value} {before args : List Value} {nt : Option ObjectId} {ctor : Bool} (b : Bound h obj target boundThis before ctor) :
    Chain h obj recv args nt target boundThis (before ++ args) (some (substitute obj target nt)) ctor
  | more {obj target : ObjectId} {boundThis recv : Value} {before args : List Value} {nt : Option ObjectId} {ctor : Bool} (b : Bound h obj target boundThis before ctor)
      (rest : Chain h target boundThis (before ++ args) (some (substitute obj target nt))
        inner last values next ctor) :
    Chain h obj recv args nt inner last values next ctor

theorem Chain.call_iff (chain : Chain h obj recv args nt inner last values next ctor) :
    Runs dispatch h (call (.object obj) recv args) final out ↔
      Runs dispatch h (call (.object inner) last values) final out := by
  induction chain with
  | one b => exact b.call_iff
  | more b _ ih => exact b.call_iff.trans ih

theorem Chain.construct_iff (chain : Chain h obj recv args nt inner last values next ctor)
    (enabled : ctor = true) :
    Runs dispatch h (construct obj args nt) final out ↔
      Runs dispatch h (construct inner values next) final out := by
  induction chain with
  | one b => subst_vars; exact b.construct_iff
  | more b _ ih => subst_vars; exact b.construct_iff.trans (ih rfl)

end Ecma262.Runtime.FunctionBind
