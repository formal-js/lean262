module

public import Ecma262.Runtime.ArraySplice.Bounds
public import Ecma262.Runtime.ArrayMoves.Dense

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArraySplice
open ReferenceRecords
open ArrayMoves (PrivateResult readAt rendered check_eq)
open StandardConstructors.Array (Contents)
open DestructuringAudit.Fresh (install newLength array_index)
open TemplateAudit (Arrays)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {o a proto : ObjectId} {r : Realm} {h z : Heap} {c : Cell}
  {n i j start del : Nat} {items vs : List Value} {out : Outcome Unit} {x : Action}

/-- The value to be stored at each writeIndex. There is no read at all
in the skipped interval or for the inserted values. -/
def feed (δ : Dispatch) (o : ObjectId) (start del : Nat) (items : List Value)
    (i : Nat) : Effect Value :=
  if i < start then readAt δ o i
  else if member : i-start < items.length then success items[i-start]
  else readAt δ o (i-items.length+del)

private inductive Writes (δ : Dispatch) (o a : ObjectId) (i : Nat) : Action → Effect Value → Prop
  | retain : Writes δ o a i (.retain o a i) (readAt δ o i)
  | insert : Writes δ o a i (.insert a i v) (success v)
  | dense {j : Nat} : Writes δ o a i (.dense o a j i) (readAt δ o j)

theorem copy_length (bound : start + del ≤ n) :
    (copying o a n start del items).length = n + items.length - del := by
  simp [copying,copyBefore,newItems,copyAfter]; omega

private theorem writes_at
    (atI : (copying o a n start del items)[i]? = some x) :
    Writes δ o a i x (feed δ o start del items i) := by
  rw [copying,List.append_assoc] at atI
  have front : (copyBefore o a start).length = start := by simp [copyBefore]
  have middle : (newItems a start items).length = items.length := by simp [newItems]
  unfold feed
  split
  next lt =>
    rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)] at atI
    simp only [copyBefore,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add,
      Option.some.injEq] at atI
    subst x
    exact .retain
  next ge =>
    rw [List.getElem?_append_right (by omega),front] at atI
    split
    next lt =>
      rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)] at atI
      simp only [newItems,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,
        Option.some.injEq,Nat.add_sub_of_le (Nat.le_of_not_lt ge)] at atI
      subst x
      exact .insert
    next hi =>
      rw [List.getElem?_append_right (by omega),middle] at atI
      obtain ⟨ok,eq⟩ := List.getElem?_eq_some_iff.mp atI
      simp only [copyAfter,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add,
        show start+items.length+(i-start-items.length) = i by omega,
        show start+del+(i-start-items.length) = i-items.length+del by omega] at eq
      subst x
      exact .dense

private theorem step {input : Effect Value}
    (arrays : Arrays δ) (kept : PrivateResult δ o a)
    (live : h.objects a = some c) (state : Contents proto n vs c) (room : vs.length < n)
    (write : Writes δ o a vs.length x input) (run : act δ x h z out) :
    (∃ e, input h z (.error e) ∧ out = .error e) ∨
    (∃ v m b, input h m (.ok v) ∧ z.objects a = some b ∧
      Contents proto n (vs ++ [v]) b ∧ out = .ok ()) := by
  have finish {m : Heap} {v : Value} {s : JSString}
      (found : m.objects a = some c)
      (fmt : Number.ToString (.ofInt vs.length) decimal s)
      (put : ArrayMoves.update δ a (.defineOwn (.str s) (dataDescriptor v)) m z out) :
      ∃ b, z.objects a = some b ∧ Contents proto n (vs ++ [v]) b ∧ out = .ok () := by
    have defn : Runs δ m (createDataPropertyOrThrow a (.str s) v) z out := by
      rw [← check_eq] at put
      exact put
    obtain ⟨rfl,eq⟩ := (state.ready.definition arrays found fmt v _ _).mp defn
    have bound := state.ready.shape.bound
    have lt : vs.length < 2^32-1 := by omega
    have next := state.add v ((array_index fmt).mpr ⟨rfl,lt⟩) fmt
    rw [newLength,ite_eq_left lt,Nat.max_eq_left (by omega)] at next
    exact ⟨_,Heap.get_set ..,next,eq⟩
  cases write with
  | retain =>
    rw [act,rendered] at run
    obtain ⟨s,fmt,read⟩ := run
    rcases read with ⟨m,v,get,put⟩|⟨e,bad,eq⟩
    · obtain ⟨b,next,state,eq⟩ := finish (kept _ _ _ _ _ live get) fmt put
      exact .inr ⟨v,m,b,⟨s,fmt,get⟩,next,state,eq⟩
    · exact .inl ⟨_,⟨s,fmt,bad⟩,eq⟩
  | dense =>
    simp only [act,rendered] at run
    obtain ⟨dst,fd,src,fs,read⟩ := run
    rcases read with ⟨m,v,get,put⟩|⟨e,bad,eq⟩
    · obtain ⟨b,next,state,eq⟩ := finish (kept _ _ _ _ _ live get) fd put
      exact .inr ⟨v,m,b,⟨src,fs,get⟩,next,state,eq⟩
    · exact .inl ⟨_,⟨src,fs,bad⟩,eq⟩
  | insert =>
    rw [act,rendered] at run
    obtain ⟨dst,fmt,put⟩ := run
    obtain ⟨b,next,state,eq⟩ := finish live fmt put
    exact .inr ⟨_,h,b,⟨rfl,rfl⟩,next,state,eq⟩

private theorem completed {xs : List Action} (arrays : Arrays δ) (kept : PrivateResult δ o a)
    (live : h.objects a = some c) (state : Contents proto n vs c)
    (room : vs.length + xs.length ≤ n)
    (position : ∀ j x, xs[j]? = some x →
      Writes δ o a (vs.length+j) x (feed δ o start del items (vs.length+j)))
    (pre : Prefix δ xs h z) :
    ∃ final values, z.objects a = some final ∧ values.length = xs.length ∧
      Contents proto n (vs ++ values) final ∧
      ∀ j v, values[j]? = some v →
        ∃ before after, feed δ o start del items (vs.length+j) before after (.ok v) := by
  induction pre generalizing c vs with
  | nil => exact ⟨_,[],live,rfl,by simpa using state,by simp⟩
  | @cons x h m z rest first more ih =>
    rw [List.length_cons] at room
    rcases step arrays kept live state (by omega) (position 0 x rfl) first with
      ⟨_,_,bad⟩|⟨v,mid,b,get,found,next,_⟩
    · contradiction
    obtain ⟨cell,values,here,len,contents,read⟩ := ih found next (by simp; omega)
      (by
        intro j y atJ
        simpa [Nat.add_assoc,Nat.add_comm 1] using position (j+1) y
          (by simpa using atJ))
    refine ⟨cell,v::values,here,by simp [len],by simpa using contents,?_⟩
    intro j value atJ
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atJ
      subst value
      exact ⟨_,_,get⟩
    | succ j =>
      simpa [Nat.add_assoc,Nat.add_comm 1] using
        read j value (by simpa using atJ)

theorem dense_prefix {xs ys : List Action} (arrays : Arrays δ) (kept : PrivateResult δ o a)
    (bound : start+del ≤ n)
    (created : ArrayPublic.Species.ordinary r (n+items.length-del) h m (.ok a))
    (pre : Prefix δ xs m z) (splitAt : copying o a n start del items = xs ++ ys) :
    ∃ final values, z.objects a = some final ∧ values.length = xs.length ∧
      Contents r.arrayProto (n+items.length-del) values final ∧
      ∀ j v, values[j]? = some v → ∃ before after, feed δ o start del items j before after (.ok v) := by
  have len := copy_length (o := o) (a := a) (items := items) bound
  rw [splitAt,List.length_append] at len
  unfold ArrayPublic.Species.ordinary at created
  split at created
  · cases created.2
  obtain ⟨b,_,rfl,same⟩ := created
  cases same
  have state := StandardConstructors.Array.fresh r r.arrayProto (n := n+items.length-del) (by omega)
  have pos : ∀ j x, xs[j]? = some x →
      Writes δ o a (([] : List Value).length+j) x (feed δ o start del items (([] : List Value).length+j)) := by
    intro j x atJ
    have lt := (List.getElem?_eq_some_iff.mp atJ).choose
    simp only [List.length_nil,Nat.zero_add]
    apply writes_at (n := n)
    rw [splitAt,List.getElem?_append_left lt]
    exact atJ
  simpa using completed arrays kept (Heap.get_set _ _ _) state (by simp; omega) pos pre

/-- Every output index is an own writable, enumerable, configurable
data property, with exactly the value supplied by its live Get or item.
No absence test skips a hole in the source. -/
theorem dense_result (arrays : Arrays δ) (kept : PrivateResult δ o a)
    (bound : start+del ≤ n)
    (created : ArrayPublic.Species.ordinary r (n+items.length-del) h m (.ok a))
    (pre : Prefix δ (copying o a n start del items) m z) :
    ∃ final values, z.objects a = some final ∧ values.length = n+items.length-del ∧
      Contents r.arrayProto (n+items.length-del) values final ∧
      ∀ j v, values[j]? = some v → ∃ before after, feed δ o start del items j before after (.ok v) := by
  simpa only [copy_length bound] using
    dense_prefix arrays kept bound created pre (List.append_nil _).symm

/-- For the fresh standard result, no definition can be the source
of an abrupt completion. The failed source Get occurs after the exact
successful prefix, and therefore before the next destination write. -/
theorem dense_error (arrays : Arrays δ) (kept : PrivateResult δ o a)
    (bound : start+del ≤ n)
    (created : ArrayPublic.Species.ordinary r (n+items.length-del) h m (.ok a))
    (failed : steps δ (copying o a n start del items) m z (.error e)) :
    ∃ mid cell values, mid.objects a = some cell ∧ values.length < n+items.length-del ∧
      Contents r.arrayProto (n+items.length-del) values cell ∧
      ((values.length < start ∧ readAt δ o values.length mid z (.error e)) ∨
       (start + items.length ≤ values.length ∧
         readAt δ o (values.length-items.length+del) mid z (.error e))) := by
  obtain ⟨before,x,after,mid,eq,pre,bad⟩ := steps_error.mp failed
  obtain ⟨cell,values,here,len,state,_⟩ := dense_prefix arrays kept bound created pre eq
  have room := copy_length (o := o) (a := a) (items := items) bound
  rw [eq,List.length_append,List.length_cons] at room
  have failPos : (copying o a n start del items)[values.length]? = some x := by
    rw [eq,len,List.getElem?_append_right (by omega)]
    simp
  rcases step arrays kept here state (by omega) (writes_at failPos) bad with
    ⟨reason,read,same⟩|⟨_,_,_,_,_,_,same⟩
  · cases same
    refine ⟨_,_,values,here,by omega,state,?_⟩
    unfold feed at read
    split at read
    · exact .inl ⟨by assumption,read⟩
    split at read
    · cases read.2
    exact .inr ⟨by omega,read⟩
  · contradiction

end Ecma262.Runtime.ArraySplice
