module

public import Ecma262.Runtime.TypedIndex.Witness

@[expose] public section

namespace Ecma262.Runtime.TypedIndex
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (enter)
open TypedConstructors (Abstract)
open TypedPublic (Link publicCall)
open OperatorsAudit (coercion run_coercion followed_assoc)
open ArraySearch (Mode hit miss normalize ascending descending)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn id err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value search arg : Value} {kind : IterKind}
  {c backing : Cell} {i len n : Nat} {k : Key} {z : Extended}
  {view : TypedArraySlots} {b : BufferSlots} {w : TypedWitness}
local notation "dispatch" => ecmaDispatch initial opts host policy

variable {mode : Mode} {indices : List Nat}

theorem strict_probe (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (typed : c.typedArray = some view) (safe : i < 2^53) :
    probe dispatch o .strict search i h final out ↔
    followed (valid dispatch o (Number.ofInt i)) (fun present =>
      if present then followed (getElement dispatch o (Number.ofInt i))
        (fun v => success (search.isStrictlyEqual v))
      else success false) h final out := by
  obtain ⟨_,⟨s,rfl,text⟩,single⟩ := ArraySearch.unique_key safe
  have eq : ArraySearch.keyAt i = success (.str s) := by
    funext a b out
    exact propext (single ..)
  simp only [probe,eq,followed_success,followed,has found plain typed text safe,ArraySearch.compare]

/-- A detached view or one now out of bounds has no present indices.
A length-tracking view that shrank in place has no present indices in
the suffix. In both cases includes still compares undefined, whereas
indexOf and lastIndexOf skip those positions entirely. -/
def Absent (h : Heap) (o : ObjectId) (i : Nat) : Prop :=
  ∃ c view backing b, h.objects o = some c ∧ c.flavor = .ordinary ∧ c.typedArray = some view ∧
    h.objects view.buffer = some backing ∧ backing.buffer = some b ∧ b.growable = false ∧
      let w : TypedWitness := ⟨o,view,if b.detached then none else some b.byteLength⟩
      w.outOfBounds = true ∨ w.length ≤ i

theorem Absent.invalid (a : Absent h o i) (safe : i < 2^53) :
    valid δ o (Number.ofInt i) h final out ↔ final = h ∧ out = .ok false := by
  obtain ⟨_,_,_,_,found,_,typed,seen,slot,fixed,bad⟩ := a
  simp only [fixed_valid found typed seen slot fixed]
  have idx := (Index.typed_index_iff _ _).mpr (Index.at_ofInt i safe)
  rcases bad with off|small
  · simp [off]
  · simp [idx,Nat.not_lt.mpr small]

theorem Absent.get (a : Absent h o i) (safe : i < 2^53) :
    getElement δ o (Number.ofInt i) h final out ↔ final = h ∧ out = .ok .undefined := by
  simp [getElement,followed,a.invalid safe,success]

theorem Absent.probe (a : Absent h o i) (safe : i < 2^53) :
    TypedIndex.probe dispatch o mode search i h final out ↔
    final = h ∧ out = .ok (match mode with
      | .strict => false
      | .includes => search.sameValueZero .undefined) := by
  obtain ⟨_,_,_,_,found,plain,typed,_⟩ := _root_.id a
  cases mode
  · simp [TypedIndex.probe,followed,a.get safe]
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,go⟩; exact go
    · rintro ⟨rfl,rfl⟩; exact ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩
  · rw [strict_probe found plain typed safe]
    simp [followed,a.invalid safe,success]

/-- Every earlier probe was a miss on its own live heap. -/
inductive Misses (δ : Dispatch) (o : ObjectId) (mode : Mode) (search : Value) :
    Heap → List Nat → Heap → Prop where
  | nil {h : Heap} : Misses δ o mode search h [] h
  | cons {h mid final : Heap} {i : Nat} {indices : List Nat} (step : probe δ o mode search i h mid (.ok false))
      (rest : Misses δ o mode search mid indices final) :
      Misses δ o mode search h (i :: indices) final

theorem scan_cons :
    scan δ o mode search (i :: indices) h final out ↔
      (probe δ o mode search i h final (.ok true) ∧ out = .ok (hit i mode)) ∨
      (∃ e, probe δ o mode search i h final (.error e) ∧ out = .error e) ∨
      ∃ mid, probe δ o mode search i h mid (.ok false) ∧ scan δ o mode search indices mid final out := by
  rw [scan]
  constructor
  · rintro (⟨_,(_|_),first,after⟩|bad)
    · exact .inr (.inr ⟨_,first,after⟩)
    · obtain ⟨rfl,eq⟩ := after
      exact .inl ⟨first,eq⟩
    · exact .inr (.inl bad)
  · rintro (⟨go,eq⟩|bad|⟨_,step,tail⟩)
    · exact .inl ⟨_,true,go,rfl,eq⟩
    · exact .inr bad
    · exact .inl ⟨_,false,step,tail⟩

theorem Misses.prepend {front : List Nat} (prefixSteps : Misses δ o mode search h front mid)
    (tail : scan δ o mode search indices mid final out) :
    scan δ o mode search (front ++ indices) h final out := by
  induction prefixSteps with
  | nil => exact tail
  | cons step _ ih => exact scan_cons.mpr (.inr (.inr ⟨_,step,ih tail⟩))

/-- The exact first-hit or first-abrupt semantics. No later property
operations survive an early return, and a full miss tests the whole list. -/
theorem scan_iff :
    scan δ o mode search indices h final out ↔
      (Misses δ o mode search h indices final ∧ out = .ok (miss mode)) ∨
      ∃ front j rest m, indices = front ++ j :: rest ∧ Misses δ o mode search h front m ∧
        ((probe δ o mode search j m final (.ok true) ∧ out = .ok (hit j mode)) ∨
         ∃ e, probe δ o mode search j m final (.error e) ∧ out = .error e) := by
  constructor
  · induction indices generalizing h with
    | nil =>
      rintro ⟨rfl,eq⟩
      exact .inl ⟨.nil,eq⟩
    | cons i is ih =>
      intro go
      rcases scan_cons.mp go with hit|abrupt|⟨m,first,tail⟩
      · exact .inr ⟨[],_,_,_,rfl,.nil,.inl hit⟩
      · exact .inr ⟨[],_,_,_,rfl,.nil,.inr abrupt⟩
      rcases ih tail with ⟨rest,eq⟩|⟨front,j,rest,z,rfl,steps,stop⟩
      · exact .inl ⟨.cons first rest,eq⟩
      · exact .inr ⟨i::front,_,_,_,rfl,.cons first steps,stop⟩
  · rintro (⟨steps,rfl⟩|⟨front,j,rest,z,rfl,steps,stop⟩)
    · simpa using steps.prepend (indices := []) (final := final) (out := .ok (miss mode)) ⟨rfl,rfl⟩
    · apply steps.prepend
      exact scan_cons.mpr (stop.imp_right Or.inl)


theorem strict_skips (absent : ∀ i ∈ indices, Absent h o i ∧ i < 2^53) :
    scan dispatch o .strict search indices h final out ↔
      final = h ∧ out = .ok ArrayFn.missingIndex := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨a,safe⟩ := absent i (.head _)
    rw [scan_cons]
    simp only [a.probe safe,reduceCtorEq,and_false]
    simp [ih (fun j mem => absent j (.tail _ mem))]

theorem includes_undefined (absent : Absent h o i) (safe : i < 2^53) :
    scan dispatch o .includes .undefined (i :: indices) h final out ↔
      final = h ∧ out = .ok (.boolean true) := by
  rw [scan_cons]
  simp only [absent.probe safe,show Value.undefined.sameValueZero .undefined = true from rfl]
  simp [hit]

theorem last_negative_inf (positive : len ≠ 0)
    (coerced : ArraySearch.normalize δ r arg len h mid (.ok (.inf true))) :
    backward δ r o len search (some arg) h mid (.ok ArrayFn.missingIndex) := by
  rw [backward,ite_eq_right positive]
  exact .inl ⟨_,_,coerced,rfl,rfl⟩

theorem forward_positive_inf (positive : len ≠ 0)
    (coerced : ArraySearch.normalize δ r arg len h mid (.ok (.inf false))) :
    forward δ r o len mode search arg h mid (.ok (miss mode)) := by
  rw [forward,ite_eq_right positive]
  refine .inl ⟨_,_,coerced,?_⟩
  simp only [ascending,Extended.clamp,Nat.sub_self,List.range'_zero,scan]
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.TypedIndex
