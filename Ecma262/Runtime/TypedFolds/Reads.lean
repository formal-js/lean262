module

public import Ecma262.Runtime.TypedFolds.Public
public import Ecma262.Runtime.TypedJoin.Indexed
public import Ecma262.Runtime.TypedIndex.Fixed

@[expose] public section

namespace Ecma262.Runtime.TypedFolds
open ReferenceRecords
open ArrayFolds (indices search trial hit)
open ArrayFn (number)
open TypedJoin (Lost)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {caller r : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h m f : Heap} {o : ObjectId} {c backing : Cell}
  {view : TypedArraySlots} {b : BufferSlots} {i n : Nat} {w : TypedWitness}
  {pred thisArg acc : Value} {d : Bool}
local notation "dispatch" => ecmaDispatch caller opts host policy

theorem snapshot (valid : TypedIndex.validate δ recv h f (.ok w)) :
    recv = .object w.obj ∧ TypedJoin.Fits w ∧
    ∀ n, w.cached = some n → n < 2^53 → w.length < 2^53 := by
  cases recv <;> simp only [TypedIndex.validate,ReferenceRecords.failure] at valid
  all_goals first | cases valid.2 | skip
  obtain ⟨_,_,sample,more⟩ := followed_ok.mp valid
  split at more
  · cases more.2
  obtain ⟨_,eq⟩ := more
  cases eq
  have fits := TypedJoin.fits.mp (Bool.eq_false_iff.mpr (by assumption))
  refine ⟨?_,fits,fun _ => TypedJoin.length_bound fits⟩
  obtain ⟨_,_,_,rest⟩ := followed_ok.mp sample
  obtain ⟨_,_,_,observed⟩ := followed_ok.mp rest
  split at observed
  · cases observed.2; rfl
  obtain ⟨_,_,_,_,same⟩ := followed_ok.mp observed
  cases same
  rfl

theorem lost_element (bad : Lost δ h o i) :
    element δ o i h f out ↔ f = h ∧ out = .ok .undefined := by
  rw [get_element,TypedIndex.getElement,followed]
  constructor
  · rintro (⟨_,_,test,rest⟩|⟨_,badStep,_⟩)
    · obtain ⟨rfl,eq⟩ := (bad _ _).mp test
      cases eq
      exact rest
    · cases ((bad _ _).mp badStep).2
  · intro done
    exact .inl ⟨h,false,(bad _ _).mpr ⟨rfl,rfl⟩,done⟩

def test (δ : Dispatch) (r : Realm) (o : ObjectId) (pred thisArg : Value) (i : Nat) (v : Value) :=
  followed (dispatchCall δ pred thisArg [v,number i,.object o]) fun answer =>
    success (if answer.toBoolean r.options.web then some (hit i v) else none)

/-- At any live typed view, converting the safe index to a key and going
through [[Get]] (find) agrees with a direct TypedArrayGetElement (reduce).
No assumption that earlier callbacks preserved the backing store. -/
theorem trial_get (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (typed : c.typedArray = some view) (safe : i < 2^53) :
    trial dispatch r o pred thisArg i h f out ↔
      followed (element dispatch o i) (test dispatch r o pred thisArg i) h f out := by
  rw [trial,ArrayFolds.trialWith,←ArrayFolds.key_effect (δ := dispatch) safe r]
  change followed (run dispatch (indexKey i)) (fun k => followed (method dispatch o
    (.get k (.object o))) (test dispatch r o pred thisArg i)) h f out ↔ _
  rw [ArrayJoin.readAt_eq]
  simp only [followed,TypedJoin.indexed found plain typed safe,get_element]

theorem lost_search (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (typed : c.typedArray = some view) (safe : i < 2^53) (lost : Lost dispatch h o i) :
    trial dispatch r o pred thisArg i h f out ↔
      test dispatch r o pred thisArg i .undefined h f out := by
  rw [trial_get found plain typed safe,followed]
  constructor
  · rintro (⟨_,_,get,rest⟩|⟨_,get,_⟩)
    · obtain ⟨rfl,eq⟩ := (lost_element lost).mp get
      cases eq
      exact rest
    · cases ((lost_element lost).mp get).2
  · exact fun rest => .inl ⟨h,_,(lost_element lost).mpr ⟨rfl,rfl⟩,rest⟩

theorem lost_reduction (lost : Lost δ h o i) :
    combine δ o pred i acc h f out ↔
      dispatchCall δ pred .undefined [acc,.undefined,number i,.object o] h f out := by
  rw [combine,followed]
  constructor
  · rintro (⟨_,_,get,rest⟩|⟨_,get,_⟩)
    · obtain ⟨rfl,eq⟩ := (lost_element lost).mp get
      cases eq
      exact rest
    · cases ((lost_element lost).mp get).2
  · exact fun rest => .inl ⟨h,_,(lost_element lost).mpr ⟨rfl,rfl⟩,rest⟩

/-- Fixed here refers to the *buffer byte length read*: includes
resizable non-shared buffers, whose size may have changed since entry.
This covers detachment, out-of-bounds views, and shortened tracking
views where only part of the original range has become invalid. -/
theorem lost_at (found : h.objects o = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (localRead : b.growable = false) (safe : i < 2^53) :
    let w : TypedWitness := ⟨o,view,if b.detached then none else some b.byteLength⟩
    Lost δ h o i ↔ w.outOfBounds = true ∨ w.length ≤ i := by
  intro observed
  have idx := (Index.typed_index_iff _ _).mpr (Index.at_ofInt _ safe)
  have eq := fun f out => TypedIndex.fixed_valid (δ := δ) (x := Number.ofInt i) (final := f)
    (out := out) found typed seen slot localRead
  have prop : (!observed.outOfBounds && (typedIndex (Number.ofInt i)).any (· < observed.length)) =
      false ↔ observed.outOfBounds = true ∨ observed.length ≤ i := by
    rw [idx]
    cases observed.outOfBounds <;> simp
  rw [←prop]
  constructor
  · intro bad
    exact (Except.ok.inj (((eq _ _).mp ((bad h _).mpr ⟨rfl,rfl⟩)).2)).symm
  · intro yes f out
    apply (eq f out).trans
    rw [yes]

end Ecma262.Runtime.TypedFolds
