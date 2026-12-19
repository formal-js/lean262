module

public import Ecma262.Runtime.ArrayInstances.Shrink

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayInstances
open Invariants Number
set_option exponentiation.threshold 2200

theorem uint_length {i : Nat} (bound : i < 2^32) : (ofInt i).toUint32 = i := by
  obtain ⟨m,eq⟩ := Index.representable i (by omega)
  have exactBits : (ofInt i).intForBits = (i:Int) := by
    rw [Index.exact_integer eq,intForBits,eq,Nat.mul_div_cancel _ (by decide : 0 < scale)]
    rfl
  rw [Number.toUint32,bits,exactBits,BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

theorem unique_length {a : Ordinary} (h : Shape a n w) (bound : i < 2^32)
    (len : a.own lengthKey = some (lengthProp i v)) : n = i ∧ w = v := by
  rw [h.length] at len
  simp [lengthProp] at len
  exact ⟨(uint_length h.bound).symm.trans ((congrArg Number.toUint32 len.1).trans
    (uint_length bound)),len.2⟩

theorem put_same {a : Ordinary} (found : a.own k = some p) : a.put k p = a := by
  have mem : k ∈ a.order := (a.domain k).mpr (by simp [found])
  have same : (fun j => if j = k then some p else a.own j) = a.own := by
    funext j
    split
    · next eq => rw [eq,found]
    · rfl
  unfold Ordinary.put
  simp only [ite_eq_left mem,same]

private theorem frozen {a : Ordinary} {v u : Value}
    (found : a.own lengthKey = some ⟨.data v false,false,false⟩)
    (d : Descriptor) (w : Option Bool) (attrs : Attributes d) :
    a.defineOwnProperty lengthKey {d with fields := .data (some u) w} =
      (if v = u ∧ w.getD false = false then (true,a) else (false,a)) := by
  by_cases eq : v = u
  · subst u
    cases wr : w.getD false <;>
      simp [Ordinary.defineOwnProperty,found,Descriptor.validate,
        Descriptor.allowed,Descriptor.merge,Descriptor.applyFields,
        Value.sameValue,attrs.1,attrs.2,wr,put_same found]
  · simp [Ordinary.defineOwnProperty,found,Descriptor.validate,
        Descriptor.allowed,Descriptor.merge,Descriptor.applyFields,
        Value.sameValue,attrs.1,attrs.2,eq]

/-- A non-writable length admits exactly redundant value assignments with
compatible attributes. Here both lengths are already canonical uint32s. -/
theorem define_fixed {a : Ordinary} (h : Shape a old false) {n : Nat} (bound : n < 2^32)
    (d : Descriptor) (w : Option Bool) (attrs : Attributes d) :
    a.defineOwnProperty lengthKey (lengthChange d n w) =
      (if n = old ∧ w.getD false = false then (true,a) else (false,a)) := by
  have iff : Number.ofInt old = Number.ofInt n ↔ n = old := by
    refine ⟨fun eq => ?_,by intro eq; rw [eq]⟩
    exact (uint_length bound).symm.trans ((congrArg Number.toUint32 eq.symm).trans
      (uint_length h.bound))
  unfold lengthChange
  rw [frozen h.length d w attrs]
  simp only [Value.number.injEq,iff]

def FixedAt (a : Ordinary) (i : Nat) : Prop :=
  ∃ k p, Ordinary.arrayIndex k = some i ∧ a.own k = some p ∧ p.configurable = false

structure Resized (a b : Ordinary) (n : Nat) (w ok : Bool) (t : Nat) : Prop where
  shape : Shape b t w
  proto : b.prototype = a.prototype
  extensible : b.extensible = a.extensible
  preserves : Preserves a b
  stop : (ok = true ∧ t = n) ∨ (ok = false ∧ ∃ i, n ≤ i ∧ t = i+1 ∧ FixedAt a i)
  kept : ∀ k, k ≠ lengthKey → (∀ i, Ordinary.arrayIndex k = some i → i < t) →
    b.own k = a.own k

theorem Resized.above_fixed {a b : Ordinary} (h : Resized a b n w ok t)
    (fixed : FixedAt a i) : i < t := by
  obtain ⟨k,p,idx,found,locked⟩ := fixed
  obtain ⟨q,retained,_⟩ := h.preserves.retained k p found locked
  exact h.shape.elements k i idx (by simp [retained])

theorem Resized.removed {a b : Ordinary} (h : Resized a b n w ok t)
    (idx : Ordinary.arrayIndex k = some i) (hi : t ≤ i) : b.own k = none := by
  apply Classical.byContradiction
  intro present
  exact Nat.not_lt.mpr hi (h.shape.elements k i idx present)

theorem Resized.success {a b : Ordinary} (h : Resized a b n w ok t) :
    ok = true ↔ ∀ i, FixedAt a i → i < n := by
  rcases h.stop with ⟨rfl,rfl⟩ | ⟨rfl,i,lo,_,fixed⟩
  · exact ⟨fun _ _ => h.above_fixed,fun _ => rfl⟩
  · exact ⟨by simp,fun good => absurd (good i fixed) (Nat.not_lt.mpr lo)⟩

private theorem swept {a b : Ordinary} (initial : Shape a old true)
    (nlt : n < old) (result : Sweep (a.put lengthKey (lengthProp n true))
      (high (a.put lengthKey (lengthProp n true)) n) n w ok b t) :
    Resized a b n w ok t := by
  let temp := a.put lengthKey (lengthProp n true)
  have same (k : Key) (diff : k ≠ lengthKey) : temp.own k = a.own k := by
    simp [temp,Ordinary.put,diff]
  have mem : ∀ i k, (i,k) ∈ high temp n ↔
      (a.own k).isSome ∧ Ordinary.arrayIndex k = some i ∧ n ≤ i := by
    intro i k
    rw [high_iff]
    constructor <;> rintro ⟨present,idx,lo⟩
    · exact ⟨(same k (not_length idx)) ▸ present,idx,lo⟩
    · exact ⟨by rw [same k (not_length idx)]; exact present,idx,lo⟩
  have verdict : (ok = true ∧ t = n) ∨ (ok = false ∧ ∃ i, n ≤ i ∧ t = i+1 ∧ FixedAt a i) := by
    rcases result.stop with yes | ⟨no,i,k,p,found,eq,own,locked⟩
    · exact .inl yes
    · obtain ⟨_,idx,lo⟩ := (mem _ _).mp found
      exact .inr ⟨no,i,lo,eq,k,p,idx,(same k (not_length idx)).symm.trans own,locked⟩
  have bound : t < 2^32 := by
    rcases verdict with ⟨_,rfl⟩ | ⟨_,i,_,rfl,k,_,idx,_⟩
    · exact Nat.lt_trans nlt initial.bound
    · exact index_bound idx
  have pr := preserves_define a lengthKey (lengthChange {} n (some true))
  rw [define_length initial.length {} n (some true) ⟨rfl,rfl⟩] at pr
  refine ⟨⟨bound,result.length,?_⟩,result.proto,result.extensible,pr.trans result.preserves,
    verdict,?_⟩
  · intro k i idx present
    apply Nat.lt_of_not_ge
    intro hi
    by_cases own : (a.own k).isSome
    · exact present (result.removed i k ((mem i k).mpr
        ⟨own,idx,Nat.le_trans result.lower hi⟩) hi)
    · have absent : a.own k = none := by simpa using own
      refine present ((result.kept k (not_length idx) ?_).trans
        ((same k (not_length idx)).trans absent))
      intro j here
      exact False.elim (own ((mem _ _).mp here).1)
  · intro k ne low
    exact (result.kept k ne (fun i here => low i ((mem i k).mp here).2.1)).trans (same k ne)

/-- Exactly those requests that can proceed past the descriptor checks.
An existing non-configurable element can still make the operation fail. -/
def Admissible (old : Nat) (x : Bool) (d : Descriptor) (n : Nat) (w : Option Bool) :=
  Attributes d ∧ (x = true ∨ n = old ∧ w.getD false = false)

theorem resize_accepted {a : Ordinary} (initial : Shape a old x) (bound : n < 2^32)
    (ok : Admissible old x d n w) :
    ∃ t, Resized a (resize a old x d n w).2 n (w.getD x) (resize a old x d n w).1 t := by
  obtain ⟨attrs,valid⟩ := ok
  cases x
  · obtain ⟨rfl,wr⟩ := valid.resolve_left (by decide)
    simp only [resize,ge_iff_le,Nat.le_refl, ↓reduceIte,define_fixed initial bound d w attrs,wr,
      and_self,Id.run,pure]
    exact ⟨n,initial,rfl,rfl,.refl _,.inl ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩
  · by_cases le : n ≥ old
    · have pr := preserves_define a lengthKey (lengthChange d n w)
      rw [define_length initial.length d n w attrs] at pr
      simp only [resize,le, ↓reduceIte,define_length initial.length d n w attrs,Id.run,pure]
      refine ⟨n,⟨bound,by simp [Ordinary.put],?_⟩,rfl,rfl,pr,.inl ⟨rfl,rfl⟩,?_⟩
      · intro k i idx present
        apply Nat.lt_of_lt_of_le _ le
        apply initial.elements _ _ idx
        simpa [Ordinary.put,not_length idx] using present
      · intro k ne _
        simp [Ordinary.put,ne]
    · let temp := a.put lengthKey (lengthProp n true)
      let wr := if w.getD true then w else some true
      have wrTrue : wr.getD true = true := by
        unfold wr
        cases w with
        | none => rfl
        | some v => cases v <;> rfl
      have change : a.defineOwnProperty lengthKey (lengthChange d n wr) = (true,temp) := by
        rw [define_length initial.length d n wr attrs,wrTrue]
      obtain ⟨t,res⟩ := sweep d (w.getD true) temp (high temp n) attrs
        (by simp [temp,Ordinary.put]) (fun _ _ mem => ((high_iff _).mp mem).2) (high_sorted _ _)
      unfold wr at change
      simp only [resize,le, ↓reduceIte,Bool.not_true,Bool.false_eq_true,change,Id.run,pure]
      exact ⟨t,swept initial (Nat.lt_of_not_ge le) res⟩

theorem resize_rejected {a : Ordinary} (initial : Shape a old x) (bound : n < 2^32)
    (no : ¬ Admissible old x d n w) : resize a old x d n w = (false,a) := by
  by_cases le : n ≥ old
  · simp only [resize,le, ↓reduceIte,Id.run,pure]
    by_cases attrs : Attributes d
    · cases x
      · rw [define_fixed initial bound d w attrs,ite_eq_right]
        exact fun eq => no ⟨attrs,.inr eq⟩
      · exact False.elim (no ⟨attrs,.inl rfl⟩)
    · exact bad_attributes initial.length d n w attrs
  · cases x
    · simp only [resize,le, ↓reduceIte,Bool.not_false,Id.run,pure]
    · have bad : ¬ Attributes d := fun attrs => no ⟨attrs,.inl rfl⟩
      simp only [resize,le, ↓reduceIte,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        bad_attributes initial.length d n _ bad,Id.run,pure]

/-- The observable effect described in the note on Array instances' length
property, including failure at the largest non-configurable own index. -/
theorem stopped_at_largest {a : Ordinary} (initial : Shape a old x) (bound : n < 2^32)
    (ok : Admissible old x d n w) (fixed : FixedAt a i)
    (largest : ∀ j, FixedAt a j → j ≤ i) (lo : n ≤ i) :
    (resize a old x d n w).1 = false ∧
    Resized a (resize a old x d n w).2 n (w.getD x) false (i+1) := by
  obtain ⟨t,h⟩ := resize_accepted initial bound ok
  have hi := h.above_fixed fixed
  rcases h.stop with ⟨_,rfl⟩ | ⟨fail,j,_,rfl,found⟩
  · omega
  · have le := largest _ found
    have eq : j = i := by omega
    subst j
    rw [fail] at h
    exact ⟨fail,h⟩

end Ecma262.Runtime.ArrayInstances
