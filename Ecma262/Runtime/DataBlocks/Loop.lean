module

public import Ecma262.Runtime.DataBlocks.Local

@[expose] public section

namespace Ecma262.Runtime.DataBlocks
open Memory (Bytes)

/-- Byte-by-byte assignment, with the read occurring before each
write. A read or write outside the domain has no transition. -/
inductive CopyLoop (source target : Nat) : Store → Nat → Nat → Nat → Store → Prop
  | stop : CopyLoop source target state i j 0 state
  | step {xs ys : Bytes}
      (read : state source = some xs) (value : xs[i]? = some x)
      (write : state target = some ys) (fits : j < ys.length)
      (next : CopyLoop source target (update state target (ys.set j x)) (i+1) (j+1) n final) :
      CopyLoop source target state i j (n+1) final

variable {δ : Dispatch} {h : Heap} {n i j source target : Nat} {xs ys : Bytes}

theorem CopyLoop.unique {s a b : Store} (p : CopyLoop source target s i j n a)
    (q : CopyLoop source target s i j n b) : a = b := by
  induction p generalizing b with
  | stop => cases q; rfl
  | step read value write _ _ ih =>
    cases q with
    | step r v w _ rest =>
      rw [read] at r
      rw [write] at w
      cases r; cases w
      rw [value] at v
      cases v
      exact ih rest

theorem CopyLoop.effect {s a : Store} (p : CopyLoop source target s i j n a)
    (ne : source ≠ target) (read : s source = some xs) (write : s target = some ys) :
    Copied s a source target i j n := by
  induction p generalizing ys with
  | stop =>
    refine ⟨ne,fun _ _ => rfl,_,_,_,read,write,write,rfl,?_⟩
    intro k
    rw [ite_eq_right (by omega)]
  | @step s i x j n final xs' ys' r val w fit _ ih =>
    rw [read] at r
    rw [write] at w
    cases r; cases w
    obtain ⟨_,frame,old,mid,result,src,dst,after,len,bytes⟩ :=
      ih (by rw [other s _ ne,read]) (get_update ..)
    rw [other s _ ne,read] at src
    rw [get_update] at dst
    cases src; cases dst
    refine ⟨ne,fun k diff => (frame k diff).trans (other _ _ diff),xs,ys',result,
      read,write,after,by simpa using len,?_⟩
    intro k
    rw [bytes,List.getElem?_set]
    by_cases pos : j = k
    · subst k
      simp [fit,val]; omega
    by_cases inside : j ≤ k ∧ k < j + (n+1)
    · rw [ite_eq_left (by omega),ite_eq_left inside]
      congr 1
      omega
    · rw [ite_eq_right (by omega),ite_eq_right inside,ite_eq_right (by omega)]

theorem CopyLoop.exists (s : Store) (ne : source ≠ target)
    (read : s source = some xs) (write : s target = some ys)
    (src : i+n ≤ xs.length) (dst : j+n ≤ ys.length) :
    ∃ a, CopyLoop source target s i j n a := by
  induction n generalizing i j s ys with
  | zero => exact ⟨s,.stop⟩
  | succ n ih =>
    have bound : i < xs.length := by omega
    let a := update s target (ys.set j xs[i])
    have r : a source = some xs := (other s _ ne).trans read
    obtain ⟨b,steps⟩ := ih (i := i+1) (j := j+1) a r (get_update ..) (by omega)
      (by rw [List.length_set]; omega)
    exact ⟨b,.step read (List.getElem?_eq_getElem bound) write (by omega) steps⟩

theorem Copied.unique {s a b : Store} (p : Copied s a source target i j n)
    (q : Copied s b source target i j n) : a = b := by
  funext k
  by_cases diff : k = target
  · subst k
    obtain ⟨xs,ys,u,r,w,final,_,first⟩ := p.bytes
    obtain ⟨xs',ys',v,r',w',final',_,last⟩ := q.bytes
    rw [r] at r'
    rw [w] at w'
    cases r'; cases w'
    rw [final,final']
    exact congrArg some (List.ext_getElem? fun k => (first k).trans (last k).symm)
  · rw [p.frame _ diff,q.frame _ diff]

/-- The operational slice replacement gives precisely the store reached
by iterating the numbered steps, even when the two byte lists are equal. -/
theorem local_iff (s final : Store) (ne : source ≠ target)
    (read : s source = some xs) (write : s target = some ys)
    (src : i+n ≤ xs.length) (dst : j+n ≤ ys.length) :
    CopyLoop source target s i j n final ↔
      ∃ result, Runs δ h (copyDataBlockBytes (.localBytes ys) j (.localBytes xs) i n)
        h (.ok (.localBytes result)) ∧ final = update s target result := by
  have run := (local_copy (δ := δ) (h := h) (h' := h) src dst).mpr ⟨rfl,rfl⟩
  constructor
  · intro p
    exact ⟨_,run,(p.effect ne read write).unique (copy s ne read write src dst run).2⟩
  · rintro ⟨result,actual,rfl⟩
    obtain ⟨a,p⟩ := CopyLoop.exists s ne read write src dst
    rw [← (p.effect ne read write).unique (copy s ne read write src dst actual).2]
    exact p

end Ecma262.Runtime.DataBlocks
