module

public import Ecma262.Runtime.TypedJoin.Resize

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

/-- Every receiver without [[TypedArrayName]] is rejected by the
measuring accessors and buffer. The tag accessor instead returns
undefined. A proxy's empty slot therefore cannot be forwarded to
its target by these getters. -/
def Unbranded (h : Heap) (recv : Value) : Prop :=
  match recv with
  | .object o => ∃ c, h.objects o = some c ∧ c.typedArray = none ∧
      c.pendingTyped = none ∧ c.undefinedSlots.contains "TypedArrayName" = false
  | _ => True

theorem Unbranded.entered (no : Unbranded h recv) (r : Realm) (fn : ObjectId) :
    Unbranded (enter h r fn) recv := by
  cases recv <;> exact no

theorem Unbranded.missing (no : Unbranded h recv)
    (absent : Effect Value) (present : ObjectId → TypedArraySlots → Effect Value) :
    inspect recv absent present h z out ↔ absent h z out := by
  cases recv <;> try exact Iff.rfl
  obtain ⟨_,found,slot,_⟩ := no
  rw [inspected found,slot]

theorem Unbranded.getters (no : Unbranded h recv) :
    (buffer recv h z out ↔ z = h ∧ out = .error (.fault .typeError)) ∧
    (tag recv h z out ↔ z = h ∧ out = .ok .undefined) := by
  cases recv <;> try exact ⟨Iff.rfl,Iff.rfl⟩
  obtain ⟨_,found,slot,pending,unnamed⟩ := no
  rw [buffer_at found,bufferOf,tagged found,brand,slot,pending,unnamed]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem unbranded (ins : Abstract r h) (no : Unbranded h recv) (field : Metric) :
    (Runs dispatch h (TypedJoin.access r (.str field.label) recv) z out ↔ TypeError r h z out) ∧
    (Runs dispatch h (TypedJoin.access r (key "buffer") recv) z out ↔ TypeError r h z out) ∧
    (Runs dispatch h (TypedJoin.access r (.sym r.tagSymbol) recv) z out ↔ z = h ∧ out = .ok .undefined) := by
  obtain ⟨f,_,_,_,a⟩ := public_measure (base := base) (opts := opts) (host := host)
    (policy := policy) ins recv field
  obtain ⟨g,_,_,_,b⟩ := public_buffer (base := base) (opts := opts) (host := host)
    (policy := policy) ins recv
  obtain ⟨t,_,d⟩ := public_tag (base := base) (opts := opts) (host := host)
    (policy := policy) ins recv
  rw [a,b,d]
  exact ⟨observed_typeError (fun _ _ => (no.entered r f).missing _ _),
    observed_typeError (fun _ _ => (no.entered r g).getters.1),
    installed_success (fun _ _ => (no.entered r t).getters.2)⟩

theorem Unbranded.validate (no : Unbranded h recv) :
    TypedIndex.validate δ recv h z out ↔ z = h ∧ out = .error (.fault .typeError) := by
  cases recv <;> try exact Iff.rfl
  obtain ⟨_,found,slot,_⟩ := no
  rw [TypedIndex.validate,TypedIndex.bounds,TypedIndex.witness,TypedIndex.slots]
  simp only [OperatorsAudit.followed_assoc]
  rw [followed]
  constructor
  · rintro (⟨_,_,⟨_,see,rfl,eq⟩,rest⟩ | ⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    cases see.symm.trans found
    simp only [slot,followed_failure] at rest
    exact rest
  · intro done
    refine .inl ⟨_,_,⟨_,found,rfl,rfl⟩,?_⟩
    simp only [slot,followed_failure]
    exact done

theorem unbranded_methods (ins : Abstract r h) (no : Unbranded h recv) (args : List Value) :
    (Runs dispatch h (TypedPublic.publicCall r (lit "join") recv args) z out ↔
      TypeError r h z out) ∧
    (Runs dispatch h (TypedPublic.publicCall r (lit "toLocaleString") recv args) z out ↔
      TypeError r h z out) := by
  obtain ⟨f,_,a⟩ := public_join (base := base) (opts := opts) (host := host)
    (policy := policy) ins recv args
  obtain ⟨g,_,b⟩ := public_locale (base := base) (opts := opts) (host := host)
    (policy := policy) ins recv args
  rw [a,b]
  constructor
  · apply observed_typeError
    intro last res
    simp [join,followed,(no.entered r f).validate]
    grind
  · apply observed_typeError
    intro last res
    simp [locale,followed,(no.entered r g).validate]
    grind

/-- A detached buffer and a range truncated by resize have the same
method/measurement distinction. The buffer identity and element brand
remain accessible and both join methods throw before any user code. -/
theorem Current.invalidated (now : Current h o v b) (ins : Abstract r h)
    (bad : (sample o v b).outOfBounds = true) (args : List Value) :
    (∀ field : Metric, Runs dispatch h (TypedJoin.access r (.str field.label) (.object o)) z out ↔
      z = h ∧ out = .ok (.number .zero)) ∧
    (Runs dispatch h (TypedJoin.access r (key "buffer") (.object o)) z out ↔
      z = h ∧ out = .ok (.object v.buffer)) ∧
    (Runs dispatch h (TypedJoin.access r (.sym r.tagSymbol) (.object o)) z out ↔
      z = h ∧ out = .ok (.string (typedArrayName v.element))) ∧
    (Runs dispatch h (TypedPublic.publicCall r (lit "join") (.object o) args) z out ↔
      TypeError r h z out) ∧
    (Runs dispatch h (TypedPublic.publicCall r (lit "toLocaleString") (.object o) args) z out ↔
      TypeError r h z out) := by
  obtain ⟨_,found,_,slot⟩ := now.obj
  refine ⟨fun field => ?_,(identity ins found slot).1,(identity ins found slot).2,
    now.rejected ins bad args⟩
  rw [now.access ins field,invalid bad]

end Ecma262.Runtime.TypedJoin
