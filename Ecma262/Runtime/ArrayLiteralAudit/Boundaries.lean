module

public import Ecma262.Runtime.ArrayLiteralAudit.Execution
public import Ecma262.Runtime.ArrayInstances.Coercion

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayLiteralAudit
open ReferenceRecords ArrayInstances Number LiteralObjects
open DestructuringAudit (appendValue)
open DestructuringAudit.Fresh (Ready install data lengthAfter)
open TemplateAudit (Arrays Exact)
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {h final : Heap} {c : Cell} {i n : Nat}

/-- Rounding a larger counter to binary64, even to infinity, never makes
it a legal length again. -/
theorem length_iff (n : Nat) :
    (ofInt (ofInt n).toUint32).sameValueZero (ofInt n) = true ↔ n < 2^32 := by
  rw [valid_number]
  constructor
  · rintro (neg|⟨i,small,eq⟩)
    · rw [Ecma262.Runtime.DestructuringAudit.Fresh.nat_int,roundTicks] at neg
      dsimp only at neg
      split at neg <;> cases neg
    · obtain ⟨m,exactI⟩ := Index.representable i (by omega)
      rw [Index.exact_integer exactI,Ecma262.Runtime.DestructuringAudit.Fresh.nat_int] at eq
      exact (Index.integer_unique exactI (by omega) eq).symm ▸ small
  · exact fun small => .inr ⟨_,small,rfl⟩

private theorem query {p : Program α} {k : α → Program β} (proof : Exact δ h p h v) :
    Runs δ h (Program.bind p k) final out ↔ Runs δ h (k v) final out := by
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    obtain ⟨rfl,rfl⟩ := (proof _ _).mp first
    exact rest
  · exact fun run => ⟨_,_,proof.run,run⟩

def extended (c : Cell) (n : Nat) : Cell :=
  {c with base := c.base.put lengthKey (lengthProp n true)}

theorem extend_ready (ready : Ready c i) (growth : i ≤ n) (small : n < 2^32) :
    Ready (extended c n) n := by
  have shape : Shape (extended c n).base n true := by
    refine ⟨small,by simp [extended,Ordinary.put],?_⟩
    intro k j idx present
    exact Nat.lt_of_lt_of_le (ready.shape.elements _ _ idx
      (by simpa [extended,Ordinary.put,ArrayInstances.not_length idx] using present)) growth
  refine ⟨replace ready.valid shape,shape,ready.extensible,?_⟩
  intro k p ne found
  exact ready.defaultData k p ne (by simpa [extended,Ordinary.put,ne] using found)

private def desc (n : Nat) : Descriptor := { fields := .data (some (.number (ofInt n))) none }

theorem setting (live : h.objects o = some c) (use : UsesArray δ h o c r)
    (shape : Shape c.base i true) (growth : i ≤ n) :
    Runs δ h (invoke o (.set lengthKey (.number (ofInt n)) (.object o))) final out ↔
      if n < 2^32 then final = h.set o (extended c n) ∧ out = .ok true
      else final = h ∧ out = .error (.fault .rangeError) := by
  have own : Exact δ h (invoke o (.own lengthKey)) h (some (lengthProp i true)) := by
    intro last answer
    rw [ArrayInstances.method_iff (p := .done (c.base.own lengthKey)) live use rfl,
      shape.length]
    exact done_iff
  rw [ArrayInstances.method_iff (p := ordinarySet ..) live use rfl]
  unfold ordinarySet
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ by rfl,query own]
  let update (current : Option Property) := match current with
    | none => createDataProperty o lengthKey (.number (ofInt n))
    | some ⟨.data _ true,_,_⟩ => invoke o (.defineOwn lengthKey (desc n))
    | _ => Program.done false
  change Runs δ h (Program.bind (invoke o (.own lengthKey)) update) final out ↔ _
  rw [query own]
  change Runs δ h (invoke o (.defineOwn lengthKey (desc n))) final out ↔ _
  rw [invoked_define live use]
  simp only [arrayDefine, ↓reduceIte]
  rw [set_number_iff (z := ofInt n) (w := none) live shape rfl]
  simp only [length_iff]
  split
  next small =>
    rw [uint_length small]
    have resize_eq : resize c.base i true (desc n) n none =
        (true,(extended c n).base) := by
      simp only [resize,growth,ite_true]
      exact define_length shape.length (desc n) n none ⟨rfl,rfl⟩
    rw [resize_eq]
    rfl
  · rfl

/-- The counter invariant is min(nextIndex, 2^32−1), even if earlier
steps defined non-index keys beyond the maximum. Every elision uses
ordinary Set and the actual array exotic length operation. -/
theorem holes_iff (arrays : Arrays δ) (live : h.objects o = some c)
    (ready : Ready c (lengthAfter i)) (width : Nat) :
    Runs δ h (accumulateElision o i width) final out ↔
      if i+width < 2^32 then final = h.set o (extended c (i+width)) ∧ out = .ok (i+width)
      else final = h ∧ out = .error (.fault .rangeError) := by
  obtain ⟨r,use⟩ := arrays h o c ready.valid
  change run δ _ _ _ _ ↔ _
  have growth : lengthAfter i ≤ i+width := by unfold lengthAfter; omega
  rw [run_holes,lengthWrite,← run_invoke]
  simp only [followed,run,setting live use ready.shape growth]
  split <;> simp [success,and_assoc]

theorem store_iff (arrays : Arrays δ) (live : h.objects o = some c)
    (ready : Ready c (lengthAfter i)) (v : Value) :
    Runs δ h (addElement o i v) final out ↔
      ∃ s, Number.ToString (ofInt i) decimal s ∧
        final = h.set o (install c (lengthAfter i) i (.str s) v) ∧ out = .ok (i+1) := by
  change run δ _ _ _ _ ↔ _
  rw [run_single,store]
  simp only [followed,DestructuringAudit.Fresh.append_iff arrays live ready]
  constructor
  · rintro (⟨_,_,⟨s,fmt,rfl,_⟩,rfl,rfl⟩|⟨_,⟨_,_,_,bad⟩,_⟩)
    · exact ⟨s,fmt,rfl,rfl⟩
    · cases bad
  · rintro ⟨s,fmt,rfl,rfl⟩
    exact .inl ⟨_,(),⟨s,fmt,rfl,trivial⟩,rfl,rfl⟩

end Ecma262.Runtime.ArrayLiteralAudit
