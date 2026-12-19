import Ecma262.Runtime.ArraySplice

namespace Ecma262.Runtime.Checks.ArraySplice
open Runtime.ArraySplice ReferenceRecords
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {n : Nat} {o a : ObjectId} {v w : Value}
  {h m z : Heap} {args : List Value} {recv : Value} {e : Abrupt}

example : run δ (ArrayFn.spliceCounts r n []) = success (0,0) := run_counts.trans zero
example : run δ (ArrayFn.spliceCounts r n [.undefined]) = success (0,n) :=
  run_counts.trans omitted
example : run δ (ArrayFn.spliceCounts r n [.undefined,.undefined,v]) = success (0,0) :=
  run_counts.trans (explicit [v])

example : clipped 4 (.inf false) = 4 ∧ clipped 4 (.inf true) = 0 ∧
    clipped 4 (.finite (-1)) = 0 ∧ clipped 4 (.finite 17) = 4 := by decide

/-- Shrink left to right, clean up right to left. -/
example : mutation o a 6 1 3 [v] =
    [.sparse o a 1 0,.sparse o a 2 1,.sparse o a 3 2,.length a 3,
     .move o 4 2,.move o 5 3,.erase o 5,.erase o 4,.assign o 1 v,.length o 4] := rfl

/-- Growth reads the last element first, even when species aliases the source. -/
example : mutation o o 5 1 1 [v,w] =
    [.sparse o o 1 0,.length o 1,.move o 4 5,.move o 3 4,.move o 2 3,
     .assign o 1 v,.assign o 2 w,.length o 6] := rfl

example : mutation o a 5 2 1 [v] =
    [.sparse o a 2 0,.length a 1,.assign o 2 v,.length o 5] := rfl

example : mutation o a 5 0 0 [] = [.length a 0,.length o 5] := rfl

/-- No HasProperty, skipped reads, species use, or explicit length write. -/
example : copying o a 6 2 2 [v] =
    [.retain o a 0,.retain o a 1,.insert a 2 v,.dense o a 4 3,.dense o a 5 4] := rfl

example : edit δ r .toSpliced o (2^32) 0 0 [] = failure .rangeError :=
  array_limit (by decide) (by decide)

example (form : Form) :
    edit δ r form o (2^53-1) 0 0 [v] = failure .typeError :=
  too_large (by simp)

/-- A missing deleted element is skipped even if there is already a
property at that name on the species result. -/
example {s : JSString} (name : Number.ToString (.ofInt 5) decimal s)
    (absent : method δ o (.has (.str s)) h z (.ok false)) :
    act δ (.sparse o a 5 0) h z (.ok ()) :=
  sparse.mpr ⟨_,name,.inl absent⟩

/-- A failing source getter precedes any definition of that index. -/
example {s : JSString} (name : Number.ToString (.ofInt 3) decimal s)
    (present : method δ o (.has (.str s)) h m (.ok true))
    (fail : method δ o (.get (.str s) (.object o)) m z (.error e)) :
    steps δ (mutation o a 5 3 1 [v]) h z (.error e) := by
  apply steps_error.mpr
  refine ⟨[],.sparse o a 3 0,[.length a 1,.assign o 3 v,.length o 5],h,rfl,.nil,?_⟩
  rw [act,ArrayMoves.rendered]
  exact ⟨_,name,.inl ⟨_,true,present,.inr ⟨_,fail,rfl⟩⟩⟩

/-- A direct source Get also covers absent properties in toSpliced. -/
example {s : JSString} (name : Number.ToString (.ofInt 0) decimal s)
    (fail : method δ o (.get (.str s) (.object o)) h z (.error e)) :
    steps δ (copying o a 3 1 1 [v]) h z (.error e) := by
  apply steps_error.mpr
  refine ⟨[],.retain o a 0,[.insert a 1 v,.dense o a 2 2],h,rfl,.nil,?_⟩
  rw [act,ArrayMoves.rendered]
  exact ⟨_,name,.inr ⟨_,fail,rfl⟩⟩

end Ecma262.Runtime.Checks.ArraySplice
