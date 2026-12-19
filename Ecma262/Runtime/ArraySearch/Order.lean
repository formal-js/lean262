module

public import Ecma262.Runtime.ArraySearch.Scan
public import Ecma262.ValueDomain.Language

@[expose] public section

namespace Ecma262.Runtime.ArraySearch
open ReferenceRecords
open OperatorsAudit (coercion run_coercion followed_assoc)
open NumberAudit (count)
open Flatten (Installed Link publicCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg x value search : Value}
  {i pos len n : Nat} {k : Key} {z : Extended}
local notation "dispatch" => ecmaDispatch initial opts host policy

variable {mode : Mode} {indices : List Nat} {b : Bool}

theorem forward_order (len start : Nat) :
    (ascending len start).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  simp [ascending]

theorem backward_order (n : Nat) : (descending n).Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  simp [descending]
  intros
  omega

theorem forward_member (start : Nat) :
    i ∈ ascending len start ↔ start ≤ i ∧ i < len := by
  simp only [ascending,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,h,eq⟩; omega
  · intro h; exact ⟨i - start,by omega,by omega⟩

theorem backward_member : i ∈ descending n ↔ i < n := by
  simp only [descending,List.mem_map,List.mem_range',Nat.one_mul,Nat.zero_add]
  constructor
  · rintro ⟨j,⟨k,h,eq⟩,e⟩; omega
  · intro h; exact ⟨n-i-1,⟨_,by omega,rfl⟩,by omega⟩

theorem forward_safe (bound : len < 2^53) (mem : i ∈ ascending len n) :
    i < 2^53 ∧ Index.At (Number.ofInt i) i := by
  have lt := Nat.lt_trans ((forward_member _).mp mem).2 bound
  exact ⟨lt,Index.at_ofInt _ lt⟩

theorem backward_safe (bound : len < 2^53) (le : n ≤ len) (mem : i ∈ descending n) :
    i < 2^53 ∧ Index.At (Number.ofInt i) i := by
  have lt := Nat.lt_trans (backward_member.mp mem) (Nat.lt_of_le_of_lt le bound)
  exact ⟨lt,Index.at_ofInt _ lt⟩

theorem comparison :
    compare mode x v = true ↔
      (x = v ∨ (ValueDomain.signedZero x ∧ ValueDomain.signedZero v)) ∧
      (mode = .strict → x ≠ .number .nan ∧ v ≠ .number .nan) := by
  cases mode <;> simp only [compare,ValueDomain.strict,ValueDomain.sameValueZero] <;> grind

def check (δ : Dispatch) (o : ObjectId) (k : Key) (mode : Mode) (search : Value) :=
  followed (method δ o (.get k (.object o))) fun v => success (compare mode search v)

theorem probe_includes (key : Index.Spelling k i) (safe : i < 2^53) :
    probe δ o .includes search i = check δ o k .includes search := by
  obtain ⟨k',spell,single⟩ := unique_key safe
  obtain ⟨s,rfl,e⟩ := key
  obtain ⟨s',rfl,f⟩ := spell
  cases (show s = s' from Subtype.ext (e.trans f.symm))
  have eq : keyAt i = success (.str s) := by
    funext a b out
    exact propext (single ..)
  simp only [probe,eq,followed_success,check]

theorem probe_strict (key : Index.Spelling k i) (safe : i < 2^53) :
    probe δ o .strict search i = followed (method δ o (.has k)) fun present =>
      if present then check δ o k .strict search else success false := by
  obtain ⟨k',spell,single⟩ := unique_key safe
  obtain ⟨s,rfl,e⟩ := key
  obtain ⟨s',rfl,f⟩ := spell
  cases (show s = s' from Subtype.ext (e.trans f.symm))
  have eq : keyAt i = success (.str s) := by
    funext a b out
    exact propext (single ..)
  simp only [probe,eq,followed_success,check]

theorem probe_absent (key : Index.Spelling k i) (safe : i < 2^53)
    (absent : Runs δ h (hasProperty o k) final (.ok false)) :
    probe δ o .strict search i h final (.ok false) := by
  rw [probe_strict key safe]
  exact .inl ⟨_,false,Conventions.method_iff.mp absent,rfl,rfl⟩

theorem probe_get (key : Index.Spelling k i) (safe : i < 2^53)
    (read : Runs δ h (get o k) final (.ok v)) :
    probe δ o .includes search i h final (.ok (search.sameValueZero v)) := by
  rw [probe_includes key safe]
  exact .inl ⟨_,_,Conventions.method_iff.mp read,rfl,rfl⟩

theorem probe_present (key : Index.Spelling k i) (safe : i < 2^53)
    (present : Runs δ h (hasProperty o k) mid (.ok true))
    (read : Runs δ mid (get o k) final (.ok v)) :
    probe δ o .strict search i h final (.ok (search.isStrictlyEqual v)) := by
  rw [probe_strict key safe]
  exact .inl ⟨_,true,Conventions.method_iff.mp present,
    .inl ⟨_,_,Conventions.method_iff.mp read,rfl,rfl⟩⟩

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

end Ecma262.Runtime.ArraySearch
