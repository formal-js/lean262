module

public import Ecma262.Runtime.ArrayInstances.Execution

@[expose] public section

namespace Ecma262.Runtime.ArrayInstances
open Invariants

variable {δ : Dispatch} {h h' : Heap} {o : ObjectId} {c : Cell}
  {r : Realm} {d : Descriptor}

def Live (h : Heap) (o : ObjectId) := ∃ c, h.objects o = some c ∧ arrayObject c

theorem shape_of_array (valid : arrayObject c) : ∃ n x, Shape c.base n x := by
  obtain ⟨_,_,_,_,n,x,⟨bound,len⟩,elements⟩ := valid
  exact ⟨n,x,bound,len,elements⟩

theorem shape_at (valid : arrayObject c) (len : arrayLength c n x) : Shape c.base n x := by
  obtain ⟨m,y,shape⟩ := shape_of_array valid
  obtain ⟨rfl,rfl⟩ := unique_length shape len.1 len.2
  exact shape

theorem replace (valid : arrayObject c) {a : Ordinary} (shape : Shape a n x) :
    arrayObject {c with base := a} :=
  ⟨valid.1,valid.2.1,valid.2.2.1,valid.2.2.2.1,n,x,⟨shape.bound,shape.length⟩,shape.elements⟩

theorem updated (h : Heap) (o : ObjectId) (valid : arrayObject c)
    {a : Ordinary} (shape : Shape a n x) :
    Live (h.set o {c with base := a}) o :=
  ⟨_,Heap.get_set _ _ _,replace valid shape⟩

theorem Shape.delete {a : Ordinary} (shape : Shape a n x) (k : Key) :
    Shape (a.delete k).2 n x := by
  by_cases same : k = lengthKey
  · subst k
    simp [Ordinary.delete,shape.length,lengthProp]
    exact shape
  unfold Ordinary.delete
  split
  · exact shape
  · split
    · refine ⟨shape.bound,by simp [Ordinary.remove,Ne.symm same,shape.length],?_⟩
      intro j i idx present
      by_cases eq : j = k
      · simp [Ordinary.remove,eq] at present
      exact shape.elements _ _ idx (by simpa [Ordinary.remove,eq] using present)
    · exact shape

theorem delete_preserves (found : h.objects o = some c) (valid : arrayObject c)
    (run : Runs δ h (saveChange o c (c.base.delete k)) h' out) : Live h' o := by
  obtain ⟨n,x,shape⟩ := shape_of_array valid
  obtain ⟨rfl,_⟩ := (save_iff found _).mp run
  split
  · exact updated _ _ valid (shape.delete k)
  · exact ⟨_,found,valid⟩

theorem resize_preserves {a : Ordinary} (shape : Shape a old x) (bound : n < 2^32)
    (d : Descriptor) (w : Option Bool) :
    ∃ t y, Shape (resize a old x d n w).2 t y := by
  by_cases can : Admissible old x d n w
  · obtain ⟨t,res⟩ := resize_accepted shape bound can
    exact ⟨_,_,res.shape⟩
  · rw [resize_rejected shape bound can]
    exact ⟨_,_,shape⟩

/-- If the conversions invoke user code, the required invariant is on
the heap after *both* normal conversions. No assumption about user code
is needed for a value-less definition or for any other property key. -/
def ConversionInvariant (δ : Dispatch) (r : Realm) (h : Heap) (o : ObjectId)
    (k : Key) (d : Descriptor) : Prop :=
  k = lengthKey → ∀ v w, d.fields = .data (some v) w →
    ∀ mid u, Runs δ h (interpret (toUint32 r.options v)) mid (.ok u) →
    ∀ next z, Runs δ mid (interpret (toNumber r.options v)) next (.ok z) →
    u.sameValueZero z = true → Live next o

theorem set_length_preserves (found : h.objects o = some c) (valid : arrayObject c)
    (callbacks : ConversionInvariant δ r h o lengthKey d)
    (run : Runs δ h (arraySetLength r o c d) h' (.ok ok)) : Live h' o := by
  by_cases no : NoValue d
  · obtain ⟨n,x,shape⟩ := shape_of_array valid
    obtain ⟨rfl,_⟩ := (define_length_only found shape no).mp run
    split
    · exact updated _ _ valid (shape.only_length _)
    · exact ⟨_,found,valid⟩
  · unfold NoValue at no
    obtain ⟨v,no⟩ := Classical.not_forall.mp no
    obtain ⟨w,no⟩ := Classical.not_forall.mp no
    have fields := Classical.not_not.mp no
    rcases (set_length_iff fields).mp run with ⟨mid,u,first,second⟩ | ⟨_,_,bad⟩
    · rcases second with ⟨next,z,second,after⟩ | ⟨_,_,bad⟩
      · unfold AfterConversions at after
        split at after
        next agree =>
          obtain ⟨a,live,initial⟩ := callbacks rfl v w fields mid u first next z second agree
          obtain ⟨b,old,x,here,len,rfl,_⟩ := after
          rw [live] at here
          cases here
          obtain ⟨_,_,shape⟩ := resize_preserves (shape_at initial len) u.bits.isLt d w
          exact updated _ _ initial shape
        next => cases after.2
      · cases bad
    · cases bad

theorem define_preserves (found : h.objects o = some c) (valid : arrayObject c)
    (callbacks : ConversionInvariant δ r h o k d)
    (run : Runs δ h (arrayDefine r o c k d) h' (.ok ok)) : Live h' o := by
  by_cases len : k = lengthKey
  · subst k
    simp only [arrayDefine, ↓reduceIte] at run
    exact set_length_preserves found valid callbacks run
  obtain ⟨n,x,shape⟩ := shape_of_array valid
  cases idx : Ordinary.arrayIndex k with
  | none =>
    obtain ⟨rfl,_⟩ := (define_nonindex found len idx).mp run
    split
    · exact updated _ _ valid (shape.nonindex len idx d)
    · exact ⟨_,found,valid⟩
  | some i =>
    have info := (define_index found shape idx).mp run
    split at info
    · exact ⟨_,info.1.symm ▸ found,valid⟩
    next can =>
      split at info
      · exact ⟨_,info.1.symm ▸ found,valid⟩
      next p accepted =>
        rw [info.1]
        exact updated _ _ valid (define_element shape idx can accepted).shape

end Ecma262.Runtime.ArrayInstances
