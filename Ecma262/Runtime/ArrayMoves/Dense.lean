module

public import Ecma262.Runtime.ArrayMoves.Algorithms
public import Ecma262.Runtime.StandardConstructors.Entries

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayMoves
open ReferenceRecords
open StandardConstructors.Array (Contents Contents.add)
open DestructuringAudit.Fresh (install newLength array_index)
open TemplateAudit (Arrays)
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Get may call arbitrary code, including code that alters subsequent
source indices. The stronger dense-result law below needs only preservation
of the unpublished result array by successful source reads. -/
def PrivateResult (δ : Dispatch) (o a : ObjectId) : Prop :=
  ∀ h m c k v, h.objects a = some c →
    method δ o (.get k (.object o)) h m (.ok v) → m.objects a = some c

def readAt (δ : Dispatch) (o : ObjectId) (i : Nat) : Effect Value :=
  fun h z out => ∃ s, Number.ToString (.ofInt i) decimal s ∧
    method δ o (.get (.str s) (.object o)) h z out

variable {δ : Dispatch} {o a proto : ObjectId} {h z : Heap} {c : Cell}
  {n i t : Nat} {vs : List Value} {out : Outcome Unit}

theorem rendered {k : Key → Effect α} {result : Outcome α} :
    followed (render i) k h z result ↔
      ∃ s, Number.ToString (.ofInt i) decimal s ∧ k (.str s) h z result := by
  simp only [followed,render,Except.ok.injEq,reduceCtorEq,and_false,exists_false,false_and,or_false]
  constructor
  · rintro ⟨m,_,⟨eq,s,fmt,rfl⟩,rest⟩
    exact ⟨s,fmt,eq ▸ rest⟩
  · rintro ⟨s,fmt,rest⟩
    exact ⟨_,_,⟨rfl,s,fmt,rfl⟩,rest⟩

private theorem create_eq {v : Value} {k : Key} :
    run δ (createDataPropertyOrThrow a k v) = update δ a (.defineOwn k (dataDescriptor v)) :=
  check_eq

/-- The draft uses ! for the definition. For the fresh exotic array with
its completed prefix, only Get can fail. Every successful write keeps the
snapshot length, even at the last legal index. -/
theorem clone_step (arrays : Arrays δ) (kept : PrivateResult δ o a)
    (live : h.objects a = some c) (state : Contents proto n vs c) (pos : i = vs.length)
    (more : i < n) :
    cloneAt δ o a n i h z out ↔
      (∃ e, readAt δ o (n-i-1) h z (.error e) ∧ out = .error e) ∨
      (∃ m v s, readAt δ o (n-i-1) h m (.ok v) ∧ Number.ToString (.ofInt i) decimal s ∧
        z = m.set a (install c n i (.str s) v) ∧ out = .ok ()) := by
  subst i
  have write {m : Heap} {v : Value} {dst : JSString}
      (read : readAt δ o (n-vs.length-1) h m (.ok v))
      (fmt : Number.ToString (.ofInt vs.length) decimal dst) :
      update δ a (.defineOwn (.str dst) (dataDescriptor v)) m z out ↔
      z = m.set a (install c n vs.length (.str dst) v) ∧ out = .ok () := by
    obtain ⟨_,_,read⟩ := read
    rw [← create_eq]
    exact state.ready.definition arrays (kept _ _ _ _ _ live read) fmt v _ _
  simp only [cloneAt,rendered]
  constructor
  · rintro ⟨src,fs,dst,fd,last⟩
    rcases last with ⟨m,v,get,put⟩|⟨e,err,eq⟩
    · have rd : readAt δ o (n-vs.length-1) h m (.ok v) := ⟨src,fs,get⟩
      exact .inr ⟨m,v,dst,rd,fd,(write rd fd).mp put⟩
    · exact .inl ⟨e,⟨src,fs,err⟩,eq⟩
  · rintro (⟨e,⟨src,fs,get⟩,rfl⟩|⟨m,v,dst,rd,fd,result⟩)
    · obtain ⟨dst,fd⟩ := Number.ToString.total (.ofInt vs.length) decimal
      exact ⟨src,fs,dst,fd,.inr ⟨e,get,rfl⟩⟩
    · have put := (write rd fd).mpr result
      obtain ⟨src,fs,get⟩ := rd
      exact ⟨src,fs,dst,fd,.inl ⟨_,_,get,put⟩⟩

/-- A successful prefix determines the data properties in ascending
destination order. Values are the results of live source Gets, with no
assumption that successive reads observe the initial state. -/
theorem dense_prefix (arrays : Arrays δ) (kept : PrivateResult δ o a)
    (live : h.objects a = some c) (state : Contents proto n vs c) (pos : i = vs.length)
    (room : i+t ≤ n) (pref : Prefix (cloneAt δ o a n) i t h z) :
    ∃ final values, z.objects a = some final ∧ values.length = t ∧
      Contents proto n (vs ++ values) final ∧
      ∀ j v, values[j]? = some v → ∃ before after, readAt δ o (n-(i+j)-1) before after (.ok v) := by
  induction pref generalizing c vs with
  | nil => exact ⟨_,[],live,rfl,by simpa using state,by simp⟩
  | @cons i h m t z first rest ih =>
    subst i
    rcases (clone_step arrays kept live state rfl (by omega)).mp first with
       ⟨_,_,bad⟩|⟨mid,v,s,read,fmt,rfl,_⟩
    · contradiction
    have small := state.ready.shape.bound
    have lt : vs.length < 2^32-1 := by omega
    have idx := (array_index fmt).mpr ⟨rfl,lt⟩
    have next := state.add v idx fmt
    rw [newLength,ite_eq_left lt,Nat.max_eq_left (by omega)] at next
    obtain ⟨cell,values,found,len,contents,get⟩ := ih (Heap.get_set _ _ _) next (by simp) (by omega)
    refine ⟨cell,v::values,found,by simp [len],by simpa using contents,?_⟩
    intro j x atJ
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atJ
      subst x
      exact ⟨_,_,read⟩
    | succ j =>
      rw [show vs.length+(j+1) = vs.length+1+j by omega]
      exact get _ _ (by simpa using atJ)

theorem dense_result (arrays : Arrays δ) (kept : PrivateResult δ o a)
    (create : fresh r n h m (.ok a))
    (done : series (cloneAt δ o a n) a 0 n m z (.ok result)) :
    result = .object a ∧ ∃ c values, z.objects a = some c ∧ values.length = n ∧
      Contents r.arrayProto n values c ∧
      ∀ j v, values[j]? = some v → ∃ before after, readAt δ o (n-j-1) before after (.ok v) := by
  obtain ⟨eq,all⟩ := series_ok.mp done
  unfold fresh at create
  split at create
  · cases create.2
  obtain ⟨b,_,rfl,same⟩ := create
  cases same
  have ready := StandardConstructors.Array.fresh r r.arrayProto (n := n) (by omega)
  refine ⟨eq,?_⟩
  simpa using dense_prefix arrays kept (Heap.get_set _ _ _) ready rfl (by simp) all

/-- If the loop fails, the array already contains its entire successful
prefix and the next descending Get is the source of the exception. -/
theorem dense_error (arrays : Arrays δ) (kept : PrivateResult δ o a)
    (create : fresh r n h m (.ok a))
    (failed : series (cloneAt δ o a n) a 0 n m z (.error e)) :
    ∃ i < n, ∃ mid c values, mid.objects a = some c ∧ values.length = i ∧
      Contents r.arrayProto n values c ∧ readAt δ o (n-i-1) mid z (.error e) := by
  obtain ⟨i,lt,mid,pref,fail⟩ := series_error.mp failed
  unfold fresh at create
  split at create
  · cases create.2
  obtain ⟨b,_,rfl,same⟩ := create
  cases same
  have ready := StandardConstructors.Array.fresh r r.arrayProto (n := n) (by omega)
  obtain ⟨cell,values,live,len,state,_⟩ := dense_prefix arrays kept (Heap.get_set _ _ _) ready
    rfl (by simp; omega) pref
  rw [List.nil_append] at state
  rw [Nat.zero_add] at fail
  rcases (clone_step arrays kept live state len.symm lt).mp fail with
     ⟨_,read,eq⟩|⟨_,_,_,_,_,_,eq⟩
  · cases eq; exact ⟨i,lt,mid,cell,values,live,len,state,read⟩
  · contradiction

end Ecma262.Runtime.ArrayMoves
