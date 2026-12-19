module

public import Ecma262.Grammar.Normalization

@[expose] public section

namespace Ecma262.Runtime.Normalization.Proof
open Grammar.Normalization

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem lookup_member {k : Nat} {entries : List (Nat × α)}
    (h : entries.lookup k = some p) : (k,p) ∈ entries := by
  obtain ⟨xs,ys,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

def source : Mapping → CodePoint
  | .point p | .mapped p .. => p

mutual
def sameTree : Mapping → Mapping → Bool
  | .point p, .point q => p == q
  | .mapped p b xs,.mapped q d ys => p == q && b == d && sameForest xs ys
  | _, _ => false
termination_by structural t _ => t

def sameForest : List Mapping → List Mapping → Bool
  | [],[] => true
  | x :: xs,y :: ys => sameTree x y && sameForest xs ys
  | _,_ => false
termination_by structural ts _ => ts
end

mutual
theorem sameTree_sound (t u : Mapping) (h : sameTree t u = true) : t = u := by
  cases t <;> cases u <;> simp [sameTree] at h
  · rw [h]
  · obtain ⟨⟨rfl,rfl⟩,rest⟩ := h
    rw [sameForest_sound _ _ rest]
termination_by structural t

theorem sameForest_sound (ts us : List Mapping) (h : sameForest ts us = true) : ts = us := by
  cases ts <;> cases us <;> simp [sameForest] at h
  · rfl
  · rw [sameTree_sound _ _ h.1,sameForest_sound _ _ h.2]
termination_by structural ts
end

/-- Every immediate child in the generated expansion tree is exactly
the tree obtained by following its source code point in the direct
mapping table. The header associates the correct key with the root. -/
def linked (entry : Nat × Mapping) : Bool :=
  match entry.2 with
  | .point _ => false
  | .mapped p _ children =>
    p.val == entry.1 && !children.isEmpty &&
    decide ((p.val < 0x1100 ∨ 0x11c3 ≤ p.val) ∧
            (p.val < 0xac00 ∨ 0xd7a4 ≤ p.val) ∧
            (p.val < 0xd800 ∨ 0xe000 ≤ p.val)) &&
    children.all (fun child => sameTree child (decomposition (source child)) &&
      decide ((source child).val < 0xd800 ∨ 0xe000 ≤ (source child).val))

theorem all_branches {xs ys : List (Nat × Mapping)} {f : Nat × Mapping → Bool}
    {c : Prop} [Decidable c] (first : xs.all f = true) (second : ys.all f = true) :
    (if c then xs else ys).all f = true := by split <;> assumption

theorem blocks_linked (k : Nat) : (decompositionBlock k).all linked = true := by
  unfold decompositionBlock
  repeat' apply all_branches
  all_goals decide +kernel

theorem direct_safe (p : CodePoint) :
    decomposition p = .point p ∨
    ∃ tag children, decomposition p = .mapped p tag children ∧ children ≠ [] ∧
      ((p.val < 0x1100 ∨ 0x11c3 ≤ p.val) ∧
       (p.val < 0xac00 ∨ 0xd7a4 ≤ p.val) ∧
       (p.val < 0xd800 ∨ 0xe000 ≤ p.val)) ∧
      ∀ child ∈ children, child = decomposition (source child) ∧
        ((source child).val < 0xd800 ∨ 0xe000 ≤ (source child).val) := by
  unfold decomposition
  cases eq : (decompositionBlock p.val).lookup p.val with
  | none => exact .inl rfl
  | some node =>
    have hit := List.all_eq_true.mp (blocks_linked _) _ (lookup_member eq)
    cases node with
    | point => contradiction
    | mapped q tag children =>
      simp only [linked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
        List.all_eq_true] at hit
      obtain ⟨⟨⟨same,ne⟩,range⟩,kids⟩ := hit
      have e : q = p := Fin.ext same
      subst q
      exact .inr ⟨tag,children,rfl,by intro empty; subst children; contradiction,
        range,fun child mem => ⟨sameTree_sound _ _ (kids child mem).1,(kids child mem).2⟩⟩

theorem direct (p : CodePoint) :
    decomposition p = .point p ∨
    ∃ tag children, decomposition p = .mapped p tag children ∧ children ≠ [] ∧
      ((p.val < 0x1100 ∨ 0x11c3 ≤ p.val) ∧
       (p.val < 0xac00 ∨ 0xd7a4 ≤ p.val) ∧
       (p.val < 0xd800 ∨ 0xe000 ≤ p.val)) ∧
      ∀ child ∈ children, child = decomposition (source child) := by
  rcases direct_safe p with eq|⟨tag,kids,eq,ne,range,links⟩
  · exact .inl eq
  · exact .inr ⟨tag,kids,eq,ne,range,fun t mem => (links t mem).1⟩

theorem jamo_point (p : CodePoint) (range : 0x1100 ≤ p.val ∧ p.val < 0x11c3) :
    decomposition p = .point p := by
  rcases direct p with eq|⟨_,_,_,_,h,_⟩
  · exact eq
  · omega

theorem syllable_point (p : CodePoint) (range : 0xac00 ≤ p.val ∧ p.val < 0xd7a4) :
    decomposition p = .point p := by
  rcases direct p with eq|⟨_,_,_,_,h,_⟩
  · exact eq
  · omega

theorem surrogate_point (p : CodePoint) (range : 0xd800 ≤ p.val ∧ p.val < 0xe000) :
    decomposition p = .point p := by
  rcases direct p with eq|⟨_,_,_,_,h,_⟩
  · exact eq
  · omega

end Ecma262.Runtime.Normalization.Proof
