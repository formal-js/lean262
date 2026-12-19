module

public import Ecma262.Grammar.ModuleSyntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar

abbrev Unique (xs : List ImportAttribute) := (xs.map ImportAttribute.key).Nodup

structure Canonical (q : ModuleRequest) : Prop where
  unique : Unique q.attributes
  sorted : q.attributes.Pairwise (fun a b => a.key.val ≤ b.key.val)

variable {xs ys : List ImportAttribute} {q p : ModuleRequest}

theorem sorted (xs : List ImportAttribute) :
    (sortAttributes xs).Pairwise (fun a b => a.key.val ≤ b.key.val) := by
  have h := List.pairwise_mergeSort
    (le := fun a b : ImportAttribute => decide (a.key.val ≤ b.key.val))
    (by intro a b c h k; simp only [decide_eq_true_eq] at *; exact List.le_trans h k)
    (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; exact List.le_total _ _) xs
  simpa only [sortAttributes,decide_eq_true_eq] using h

theorem sorted_keys (xs : List ImportAttribute) :
    validAttributeKeys (sortAttributes xs) = true ↔ Unique xs := by
  simp only [validAttributeKeys,decide_eq_true_eq]
  exact ((List.mergeSort_perm xs _).map ImportAttribute.key).nodup_iff

theorem canonical (name : JSString) (ok : Unique xs) :
    Canonical ⟨name,sortAttributes xs⟩ :=
  ⟨of_decide_eq_true ((sorted_keys xs).mpr ok),sorted xs⟩

/-- Duplicate keys are compared after decoding, independently of the
values. Distinct positions count even when both records are identical. -/
theorem duplicate_keys (xs : List ImportAttribute) :
    validAttributeKeys (sortAttributes xs) = false ↔
      ∃ i j, ∃ (hi : i < xs.length) (hj : j < xs.length), i < j ∧ xs[i].key = xs[j].key := by
  rw [← Bool.not_eq_true,sorted_keys,Unique,List.Nodup,List.pairwise_map,List.pairwise_iff_getElem]
  simp [Classical.not_forall]

private theorem one_per_key (ok : Unique xs) (x y : ImportAttribute)
    (a : x ∈ xs) (b : y ∈ xs) (eq : x.key = y.key) : x = y := by
  induction xs with
  | nil => cases a
  | cons z zs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp ok
    rcases List.mem_cons.mp a with rfl|xa <;> rcases List.mem_cons.mp b with rfl|b
    · rfl
    · exact (ne (eq.symm ▸ List.mem_map_of_mem (f := ImportAttribute.key) b)).elim
    · exact (ne (eq ▸ List.mem_map_of_mem (f := ImportAttribute.key) xa)).elim
    · exact ih tail xa b

private theorem subset_equal_length {α : Type} {as bs : List α}
    (unique : as.Nodup) (length : as.length = bs.length) (sub : as ⊆ bs) : as.Perm bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    obtain ⟨ne,nodup⟩ := List.nodup_cons.mp unique
    obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp (sub (.head _))
    refine (List.Perm.cons _ (ih (bs := before ++ after) nodup ?_ ?_)).trans List.perm_middle.symm
    · simp at length ⊢; omega
    · intro x mem
      have h := sub (.tail a mem)
      simp only [List.mem_append,List.mem_cons] at h ⊢
      rcases h with m|rfl|m
      · exact .inl m
      · contradiction
      · exact .inr m

/-- The one-sided membership test in ModuleRequestsEqual suffices for
a permutation because attribute keys are unique on the left. -/
theorem equal_iff (ok : Unique q.attributes) :
    moduleRequestsEqual q p = true ↔
      q.specifier = p.specifier ∧ q.attributes.Perm p.attributes := by
  simp only [moduleRequestsEqual,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨spec,len⟩,members⟩
    have nd : q.attributes.Nodup := (List.pairwise_map.mp ok).imp
      (by intro a b ne eq; exact ne (congrArg ImportAttribute.key eq))
    exact ⟨spec,subset_equal_length nd len (fun {_} m => members _ m)⟩
  · exact fun ⟨spec,perm⟩ => ⟨⟨spec,perm.length_eq⟩,fun _ m => perm.mem_iff.mp m⟩

theorem canonical_iff (a : Canonical q) (b : Canonical p) :
    moduleRequestsEqual q p = true ↔ q = p := by
  rw [equal_iff a.unique]
  constructor
  · rintro ⟨spec,perm⟩
    have same : q.attributes = p.attributes :=
      List.Perm.eq_of_pairwise (fun x y xmem ymem xy yx =>
        one_per_key a.unique _ _ xmem (perm.mem_iff.mpr ymem)
          (Subtype.ext (List.le_antisymm xy yx))) a.sorted b.sorted perm
    cases q; cases p; congr
  · rintro rfl; exact ⟨rfl,.refl _⟩

theorem reorder (spec : JSString) (valid : Unique xs) (perm : xs.Perm ys) :
    (ModuleRequest.mk spec (sortAttributes xs)) = ⟨spec,sortAttributes ys⟩ := by
  apply (canonical_iff (canonical _ valid)
    (canonical _ ((perm.map ImportAttribute.key).nodup_iff.mp valid))).mp
  rw [equal_iff (canonical spec valid).unique]
  exact ⟨rfl,(List.mergeSort_perm xs _).trans
    (perm.trans (List.mergeSort_perm ys _).symm)⟩

theorem add_iff (xs : List ModuleRequest) (q : ModuleRequest) :
    addModuleRequest xs q =
      if ∃ x ∈ xs, moduleRequestsEqual q x = true then xs else xs ++ [q] := by
  simp [addModuleRequest,List.any_eq_true]

/-- For canonical static requests, the first occurrence is kept and
no later attribute permutation can introduce a second request. -/
theorem add_canonical {qs : List ModuleRequest} (ok : Canonical q)
    (valid : ∀ p ∈ qs, Canonical p) :
    addModuleRequest qs q = if q ∈ qs then qs else qs ++ [q] := by
  rw [add_iff]
  have eq : (∃ p ∈ qs, moduleRequestsEqual q p = true) ↔ q ∈ qs := by
    constructor
    · rintro ⟨p,mem,same⟩
      exact (canonical_iff ok (valid _ mem)).mp same ▸ mem
    · exact fun mem => ⟨q,mem,(canonical_iff ok ok).mpr rfl⟩
  simp only [eq]

end Ecma262.Runtime.ImportAudit
