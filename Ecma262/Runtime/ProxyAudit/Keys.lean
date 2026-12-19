module

public import Ecma262.Runtime.ProxyAudit.Effects
-- The proofs of `filter_aux` and `filter_eq` follow the implementation of `List.filterM`.
import all Init.Data.List.Control

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open ReferenceRecords
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The draft's repeated membership test and removal on unchecked keys. -/
def consume : List Key → List Key → Option (List Key)
  | [], remaining => some remaining
  | k :: ks, remaining => if k ∈ remaining then consume ks (remaining.erase k) else none

theorem consume_perm (ks remaining left : List Key) :
    consume ks remaining = some left → remaining.Perm (ks ++ left) := by
  induction ks generalizing remaining with
  | nil => simp [consume]; exact fun eq => eq ▸ List.Perm.refl _
  | cons k ks ih =>
    rw [consume]
    split
    · rename_i mem
      exact fun ok => (List.perm_cons_erase mem).trans (.cons k (ih _ ok))
    · exact nofun

theorem consume_exists {ks remaining : List Key} (unique : ks.Nodup) (sub : ks ⊆ remaining) :
    ∃ left, consume ks remaining = some left := by
  induction ks generalizing remaining with
  | nil => exact ⟨_,rfl⟩
  | cons k ks ih =>
    obtain ⟨no,unique⟩ := List.nodup_cons.mp unique
    rw [consume,ite_eq_left (sub (.head _))]
    refine ih unique ?_
    intro j mem
    have diff : j ≠ k := by rintro rfl; contradiction
    rw [List.mem_erase_of_ne diff]
    exact sub (.tail _ mem)

theorem consume_all (ks remaining : List Key) :
    consume ks remaining = some [] ↔ remaining.Perm ks := by
  constructor
  · intro ok
    simpa using consume_perm _ _ _ ok
  · intro perm
    induction ks generalizing remaining with
    | nil => rw [perm.eq_nil]; rfl
    | cons k ks ih =>
      have mem := perm.mem_iff.mpr (List.mem_cons_self (a := k) (l := ks))
      rw [consume,ite_eq_left mem]
      exact ih _ (List.Perm.cons_inv ((List.perm_cons_erase mem).symm.trans perm))

private theorem cancel {xs ys zs : List Key} (perm : (xs ++ ys).Perm (xs ++ zs)) :
    ys.Perm zs := by
  induction xs with
  | nil => exact perm
  | cons x xs ih => exact ih (List.Perm.cons_inv perm)

def checked (ext : Bool) (result locked configurable : List Key) :=
  ∃ remaining, consume locked result = some remaining ∧
    (ext = true ∨ consume configurable remaining = some [])

/-- The implementation uses inclusion in both directions. The draft's
no-duplicates assertion on targetKeys is used only at this comparison
step, after all observable descriptor queries have already occurred. -/
theorem compare_keys {result target locked configurable : List Key}
    (unique : target.Nodup) (clean : result.Nodup)
    (part : target.Perm (locked ++ configurable)) (ext : Bool) :
    Proxy.validKeys ext result target locked = true ↔ checked ext result locked configurable := by
  have lockedSub : locked ⊆ target := fun _ mem =>
    part.mem_iff.mpr (List.mem_append_left _ mem)
  have noDup := (List.nodup_append.mp (unique.perm part)).1
  cases ext
  · constructor
    · intro valid
      have perm := (List.perm_ext_iff_of_nodup clean unique).mpr
        (Proxy.closed_keys _ _ _ valid)
      obtain ⟨rest,consumed⟩ := consume_exists noDup (lockedSub.trans perm.symm.subset)
      have eq := (consume_perm _ _ _ consumed).symm.trans (perm.trans part)
      exact ⟨rest,consumed,.inr ((consume_all _ _).mpr (cancel eq))⟩
    · rintro ⟨rest,consumed,bad|full⟩
      · contradiction
      have perm := ((consume_perm _ _ _ consumed).trans
        (List.Perm.append_left locked ((consume_all _ _).mp full))).trans part.symm
      simp only [Proxy.validKeys,List.all_eq_true,Bool.and_eq_true_iff,Bool.or_eq_true,
        Bool.false_eq_true,false_or,List.contains_iff_mem]
      exact ⟨fun _ mem => perm.symm.subset (lockedSub mem),fun _ mem => perm.symm.subset mem,
        fun _ mem => perm.subset mem⟩
  · simp only [Proxy.validKeys,List.all_eq_true,Bool.and_eq_true_iff,Bool.or_eq_true,
      true_or,and_true,List.contains_iff_mem]
    constructor
    · intro all
      obtain ⟨rest,ok⟩ := consume_exists (remaining := result) noDup (fun _ => all _)
      exact ⟨rest,ok,.inl rfl⟩
    · rintro ⟨rest,ok,_⟩ k mem
      exact (consume_perm _ _ _ ok).mem_iff.mpr (List.mem_append_left _ mem)

def classify (k : Key) (p : Option Property) (parts : List Key × List Key) :=
  if p.any (!·.configurable) then (k :: parts.1,parts.2) else (parts.1,k :: parts.2)

/-- Sequential descriptor queries including all changes of state between
successive keys. An undefined description joins the configurable list. -/
def inspect (δ : Dispatch) (t : ObjectId) : List Key → Effect (List Key × List Key)
  | [] => success ([],[])
  | k :: ks =>
    followed (method δ t (.own k)) fun p =>
    followed (inspect δ t ks) fun parts =>
    success (classify k p parts)

theorem partition {δ : Dispatch} {t : ObjectId} {ks : List Key} {h f : Heap}
    {parts : List Key × List Key} (seen : inspect δ t ks h f (.ok parts)) :
    ks.Perm (parts.1 ++ parts.2) := by
  induction ks generalizing h f parts with
  | nil =>
    obtain ⟨_,eq⟩ := seen
    cases eq
    exact .refl _
  | cons k ks ih =>
    rw [inspect,followed_ok] at seen
    obtain ⟨_,p,_,tail⟩ := seen
    obtain ⟨_,_,record,_,eq⟩ := followed_ok.mp tail
    cases eq
    have perm := List.Perm.cons k (ih record)
    unfold classify
    split
    · exact perm
    · exact perm.trans List.perm_middle.symm

variable {δ : Dispatch}

def checkOne (t : ObjectId) (k : Key) : Program Bool := do
  return (← invoke t (.own k)).any (!·.configurable)

theorem filter_aux (t : ObjectId) (keys acc : List Key) :
    run δ (List.filterAuxM (checkOne t) keys acc) =
      followed (inspect δ t keys) fun parts => success (parts.1.reverse ++ acc) := by
  induction keys generalizing acc with
  | nil =>
    rw [inspect,followed_success]
    exact run_done _
  | cons k ks ih =>
    rw [List.filterAuxM.eq_2]
    simp only [checkOne,Bind.bind,pure,run_bind,run_invoke,run_done,inspect,CallAudit.followed_assoc,
      followed_success]
    congr 1
    funext p
    rw [ih]
    congr 1
    funext parts
    simp only [classify]
    cases p.any (!·.configurable) <;> simp

theorem filter_eq (t : ObjectId) (keys : List Key) :
    run δ (keys.filterM (checkOne t)) =
      followed (inspect δ t keys) fun parts => success parts.1 := by
  simp only [List.filterM,Bind.bind,pure,run_bind,filter_aux,run_done,CallAudit.followed_assoc,
    followed_success,List.append_nil,List.reverse_reverse]

def readKeys (δ : Dispatch) (t : ObjectId) (reported : List Key) :=
  followed (method δ t .extensible) fun ext =>
  followed (method δ t .ownKeys) fun target =>
  followed (inspect δ t target) fun parts =>
    guardResult (Proxy.validKeys ext reported target parts.1 = true) reported

theorem keys_eq (a : Trap) :
    run δ (Proxy.ownKeys a) =
      followed (handler δ a []) fun obj =>
      followed (run δ (createListFromArrayLike a.r obj asKey)) fun ks =>
        if ks.Nodup then readKeys δ a.target ks else failure .typeError := by
  simp only [Proxy.ownKeys,Bind.bind,pure,run_bind,handler_eq]
  congr 1
  funext obj
  congr 1
  funext ks
  by_cases dup : ks.Nodup
  · simp only [dup,ite_true,isExtensible,run_bind,run_invoke,readKeys]
    congr 1
    funext ext
    congr 1
    funext target
    erw [filter_eq a.target target,CallAudit.followed_assoc]
    congr 1
    funext parts
    rw [followed_success]
    by_cases valid : Proxy.validKeys ext ks target parts.1 = true <;>
      simp [valid,guardResult,run_done,run_raise]
  · simp only [dup,ite_false]
    exact run_raise _

theorem readKeys_iff {h f : Heap} {t : ObjectId} {reported : List Key}
    (nodup : ∀ i j ext ks, method δ t .extensible h i (.ok ext) →
      method δ t .ownKeys i j (.ok ks) → ks.Nodup)
    (clean : reported.Nodup) :
    readKeys δ t reported h f (.ok ks) ↔
    ∃ i j ext target parts, method δ t .extensible h i (.ok ext) ∧
      method δ t .ownKeys i j (.ok target) ∧ inspect δ t target j f (.ok parts) ∧
      checked ext reported parts.1 parts.2 ∧ ks = reported := by
  simp only [readKeys,followed_ok]
  constructor
  · rintro ⟨i,ext,one,j,target,two,l,parts,three,test⟩
    unfold guardResult at test
    split at test
    · rename_i valid
      obtain ⟨rfl,eq⟩ := test
      cases eq
      exact ⟨_,_,_,_,_,one,two,three,(compare_keys (nodup _ _ _ _ one two) clean
        (partition three) ext).mp valid,rfl⟩
    · obtain ⟨_,eq⟩ := test
      contradiction
  · rintro ⟨i,j,ext,target,parts,one,two,three,valid,rfl⟩
    have yes := (compare_keys (nodup _ _ _ _ one two) clean (partition three) ext).mpr valid
    exact ⟨_,_,one,_,_,two,_,_,three,by rw [guardResult,ite_eq_left yes]; exact ⟨rfl,rfl⟩⟩


/-- Regardless of the target's compliance, any returned trap list is
the duplicate-free list originally reported by the handler, in that
order. Only the additional comparison to the specification's removal
loops needs the target's separate no-duplicates invariant. -/
theorem reported_keys {h f : Heap} {a : Trap} {ks : List Key}
    (success : Runs δ h (Proxy.ownKeys a) f (.ok ks)) :
    ks.Nodup ∧ ∃ i obj j l m ext target parts,
      handler δ a [] h i (.ok obj) ∧
      Runs δ i (createListFromArrayLike a.r obj asKey) j (.ok ks) ∧
      method δ a.target .extensible j l (.ok ext) ∧
      method δ a.target .ownKeys l m (.ok target) ∧
      inspect δ a.target target m f (.ok parts) ∧
      (∀ key ∈ parts.1, key ∈ ks) ∧ (ext = false → ∀ key, key ∈ ks ↔ key ∈ target) := by
  change run _ _ _ _ _ at success
  rw [keys_eq,followed_ok] at success
  obtain ⟨_,_,called,next⟩ := success
  obtain ⟨_,_,made,test⟩ := followed_ok.mp next
  split at test
  · rename_i clean
    simp only [readKeys,followed_ok] at test
    obtain ⟨_,_,ext,_,_,keys,_,parts,scanned,last⟩ := test
    unfold guardResult at last
    split at last
    · rename_i valid
      obtain ⟨rfl,eq⟩ := last
      cases eq
      refine ⟨clean,_,_,_,_,_,_,_,_,called,made,ext,keys,scanned,?_,?_⟩
      · have mem := (Bool.and_eq_true_iff.mp valid).1
        exact fun key inside => List.contains_iff_mem.mp (List.all_eq_true.mp mem key inside)
      · intro closed
        rw [closed] at valid
        exact Proxy.closed_keys _ _ _ valid
    · obtain ⟨_,bad⟩ := last
      contradiction
  · obtain ⟨_,bad⟩ := test
    contradiction

end Ecma262.Runtime.ProxyAudit
