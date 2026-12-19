module

public import Ecma262.Runtime.ArrayInstances.Keys

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayInstances
open Invariants

def lengthProp (n : Nat) (w : Bool) : Property :=
  ⟨.data (.number (Number.ofInt n)) w,false,false⟩

structure Shape (a : Ordinary) (n : Nat) (w : Bool) : Prop where
  bound : n < 2^32
  length : a.own lengthKey = some (lengthProp n w)
  elements : ∀ k i, Ordinary.arrayIndex k = some i → a.own k ≠ none → i < n

def Attributes (d : Descriptor) : Prop :=
  d.enumerable.getD false = false ∧ d.configurable.getD false = false

theorem define_length {a : Ordinary} (len : a.own lengthKey = some (lengthProp old true))
    (d : Descriptor) (n : Nat) (w : Option Bool) (h : Attributes d) :
    a.defineOwnProperty lengthKey (lengthChange d n w) =
      (true,a.put lengthKey (lengthProp n (w.getD true))) := by
  simp [Ordinary.defineOwnProperty,Descriptor.validate,len,Descriptor.allowed,
    Descriptor.merge,Descriptor.applyFields,lengthChange,lengthProp,h.1,h.2]

theorem bad_attributes {a : Ordinary} (len : a.own lengthKey = some (lengthProp old x))
    (d : Descriptor) (n : Nat) (w : Option Bool) (h : ¬ Attributes d) :
    a.defineOwnProperty lengthKey (lengthChange d n w) = (false,a) := by
  unfold Attributes at h
  cases en : d.enumerable.getD false <;> cases cf : d.configurable.getD false <;>
    simp [Ordinary.defineOwnProperty,Descriptor.validate,len,Descriptor.allowed,
      Descriptor.merge,Descriptor.applyFields,lengthChange,lengthProp,en,cf] at h ⊢

theorem lock_length {a : Ordinary} (len : a.own lengthKey = some (lengthProp n true)) :
    a.defineOwnProperty lengthKey { fields := .data none (some false) } =
      (true,a.put lengthKey (lengthProp n false)) := by
  simp [Ordinary.defineOwnProperty,Descriptor.validate,len,Descriptor.allowed,
    Descriptor.merge,Descriptor.applyFields,lengthProp]

theorem index_unique (idx : Ordinary.arrayIndex k = some i)
    (idx' : Ordinary.arrayIndex j = some i) : k = j :=
  Index.integer_unique_key ((Index.fast_path (fun _ _ => false) k i).mp idx).1
    ((Index.fast_path (fun _ _ => false) j i).mp idx').1

/-- The two possible outcomes of ArraySetLength's descending deletion loop.
The original array here already has the temporary writable length. -/
structure Sweep (a : Ordinary) (todo : List (Nat × Key)) (n : Nat) (w ok : Bool)
    (b : Ordinary) (t : Nat) : Prop where
  proto : b.prototype = a.prototype
  extensible : b.extensible = a.extensible
  preserves : Preserves a b
  length : b.own lengthKey = some (lengthProp t w)
  lower : n ≤ t
  stop : (ok = true ∧ t = n) ∨ (ok = false ∧ ∃ i k p, (i,k) ∈ todo ∧ t = i+1 ∧
    a.own k = some p ∧ p.configurable = false)
  removed : ∀ i k, (i,k) ∈ todo → t ≤ i → b.own k = none
  kept : ∀ k, k ≠ lengthKey → (∀ i, (i,k) ∈ todo → i < t) → b.own k = a.own k

private theorem deleted {a b : Ordinary} (h : a.delete k = (true,b)) :
    b.prototype = a.prototype ∧ b.extensible = a.extensible ∧ b.own k = none ∧
    ∀ j, j ≠ k → b.own j = a.own j := by
  unfold Ordinary.delete at h
  split at h
  next absent => cases h; simp [absent]
  next p found =>
    split at h
    · cases h; simp [Ordinary.remove]; grind
    · cases h

private theorem blocked {a b : Ordinary} (h : a.delete k = (false,b)) :
    b = a ∧ ∃ p, a.own k = some p ∧ p.configurable = false := by
  unfold Ordinary.delete at h
  split at h
  · cases h
  next p found =>
    split at h
    · cases h
    next no => cases h; exact ⟨rfl,p,found,by simpa using no⟩

theorem sweep (d : Descriptor) (w : Bool) (a : Ordinary) (todo : List (Nat × Key))
    (attrs : Attributes d) (len : a.own lengthKey = some (lengthProp n true))
    (valid : ∀ i k, (i,k) ∈ todo → Ordinary.arrayIndex k = some i ∧ n ≤ i)
    (ordered : todo.Pairwise (fun x y => y.1 ≤ x.1)) :
    ∃ t, Sweep a todo n w (shrink d w a todo).1 (shrink d w a todo).2 t := by
  induction todo generalizing a with
  | nil =>
    cases w
    · have pr := preserves_define a lengthKey { fields := .data none (some false) }
      rw [lock_length len] at pr
      simp only [shrink, Bool.false_eq_true, ↓reduceIte,lock_length len]
      exact ⟨n,rfl,rfl,pr,by simp [Ordinary.put],Nat.le_refl _,.inl ⟨rfl,rfl⟩,
        by simp,by intro k ne _; simp [Ordinary.put,ne]⟩
    · exact ⟨n,rfl,rfl,.refl _,len,Nat.le_refl _,.inl ⟨rfl,rfl⟩,by simp,fun _ _ _ => rfl⟩
  | cons head tail ih =>
    obtain ⟨i,k⟩ := head
    obtain ⟨idx,lo⟩ := valid i k (.head ..)
    have ne := not_length idx
    obtain ⟨upper,sorted⟩ := List.pairwise_cons.mp ordered
    have rest : ∀ j l, (j,l) ∈ tail → Ordinary.arrayIndex l = some j ∧ n ≤ j :=
      fun j l mem => valid j l (.tail _ mem)
    simp only [shrink]
    generalize eq : a.delete k = z
    obtain ⟨ok,b⟩ := z
    cases ok
    · obtain ⟨rfl,p,found,fixed⟩ := blocked eq
      have restore := define_length len d (i+1) (some w) attrs
      have pr := preserves_define b lengthKey (lengthChange d (i+1) (some w))
      rw [restore] at pr
      simp only [Bool.false_eq_true, ↓reduceIte,restore]
      refine ⟨i+1,rfl,rfl,pr,by simp [Ordinary.put],by omega,
        .inr ⟨rfl,i,k,p,.head ..,rfl,found,fixed⟩,?_,?_⟩
      · intro j l mem hi
        rcases List.mem_cons.mp mem with e | mem
        · cases e; omega
        · have h : j ≤ i := upper (j,l) mem
          omega
      · intro j diff _
        simp [Ordinary.put,diff]
    · obtain ⟨proto,ext,absent,same⟩ := deleted eq
      have pr := preserves_delete a k
      rw [eq] at pr
      obtain ⟨t,done⟩ := ih b ((same lengthKey ne.symm).trans len) rest sorted
      have le : t ≤ i := by
        rcases done.stop with ⟨_,rfl⟩ | ⟨_,j,l,p,mem,rfl,found,_⟩
        · exact lo
        · have h : j ≤ i := upper (j,l) mem
          have diff : i ≠ j := by
            rintro rfl
            rw [← index_unique idx (rest _ _ mem).1,absent] at found
            contradiction
          omega
      simp only [↓reduceIte]
      refine ⟨t,done.proto.trans proto,done.extensible.trans ext,pr.trans done.preserves,
        done.length,done.lower,?_,?_,?_⟩
      · rcases done.stop with yes | ⟨no,j,l,p,mem,tgt,found,fixed⟩
        · exact .inl yes
        · have diff : l ≠ k := by rintro rfl; rw [absent] at found; contradiction
          exact .inr ⟨no,j,l,p,.tail _ mem,tgt,(same _ diff).symm.trans found,fixed⟩
      · intro j l mem hi
        rcases List.mem_cons.mp mem with e | mem
        · cases e
          by_cases keep : ∀ j, (j,k) ∈ tail → j < t
          · exact (done.kept _ ne keep).trans absent
          · obtain ⟨u,mem,large⟩ := Classical.not_forall.mp keep |>.imp
              (fun _ bad => Classical.not_imp.mp bad)
            exact done.removed _ _ mem (Nat.le_of_not_lt large)
        · exact done.removed _ _ mem hi
      · intro l diff keep
        have ne' : l ≠ k := by
          rintro rfl
          exact Nat.not_lt.mpr le (keep i (.head ..))
        exact (done.kept _ diff (fun j mem => keep j (.tail _ mem))).trans (same _ ne')

end Ecma262.Runtime.ArrayInstances
