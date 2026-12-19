import Ecma262.Runtime.ArraySorting

namespace Checks.ArraySorting
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Sort
open ArraySorting ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {h m z : Heap} {o a cb : ObjectId} {mode : Mode}
  {recv cmp x y : Value} {e : Abrupt} {s : JSString}

/-- Even a null receiver cannot move its conversion ahead of the
invalid comparator. The receiver has no observable effect here. -/
example (copy : Bool) :
    Runs δ h (sortBuiltin r false copy recv .null) h (.error (.fault .typeError)) := by
  cases copy <;> exact .done

example :
    run δ (Sort.compareObserved r cmp .undefined .null) =
      success ⟨.one,none⟩ := by rw [compare_eq]; rfl

example :
    run δ (Sort.compareObserved r cmp .undefined .undefined) =
      success ⟨.zero,none⟩ := by rw [compare_eq]; rfl

/-- U+1F600 starts with a lead surrogate smaller than U+E000. -/
example : (compareText (lit "😀") (lit "\uE000")).number = Number.one.unaryMinus := by
  decide +kernel

example (call : dispatchCall δ (.object cb) .undefined [.null,.null] h z (.ok (.number .nan))) :
    Runs δ h (Sort.compareObserved r (.object cb) .null .null) z (.ok ⟨.zero,none⟩) := by
  change run δ _ _ _ _
  rw [compare_eq]
  exact .inl ⟨_,_,call,.inl ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩⟩

example (call : dispatchCall δ (.object cb) .undefined [.null,.null] h z (.ok (.number .negZero))) :
    Runs δ h (Sort.compareObserved r (.object cb) .null .null) z (.ok ⟨.negZero,none⟩) := by
  change run δ _ _ _ _
  rw [compare_eq]
  exact .inl ⟨_,_,call,.inl ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩⟩

example (name : Number.ToString (.ofInt 0) decimal s)
    (missing : method δ o (.has (.str s)) h z (.ok false)) :
    Runs δ h (Sort.collect o 1 .skip) z (.ok []) := by
  apply collect_ok.mpr
  refine Reads.cons (picked := none) ?_ .nil
  rw [fetch,ArrayMoves.rendered]
  exact ⟨_,name,.inl ⟨_,false,missing,rfl,rfl⟩⟩

example (name : Number.ToString (.ofInt 0) decimal s)
    (get : method δ o (.get (.str s) (.object o)) h z (.ok .undefined)) :
    Runs δ h (Sort.collect o 1 .readThrough) z (.ok [.undefined]) := by
  apply collect_ok.mpr
  refine Reads.cons (picked := some .undefined) ?_ .nil
  rw [fetch,ArrayMoves.rendered]
  exact ⟨_,name,.inl ⟨_,_,get,rfl,rfl⟩⟩

example : writes ⟨o,5,o⟩ [x,y,.undefined] .inPlace =
    [.assign o 0 x,.assign o 1 y,.assign o 2 .undefined,.erase o 3,.erase o 4] := rfl

example : writes ⟨o,3,a⟩ [x,y,.undefined] .copy =
    [.insert a 0 x,.insert a 1 y,.insert a 2 .undefined] := rfl

/-- A failed deletion leaves earlier writes visible and suppresses
the deletion at index 2. -/
example (name : Number.ToString (.ofInt 1) decimal s)
    (first : ArraySplice.act δ (.assign o 0 x) h m (.ok ()))
    (refused : method δ o (.delete (.str s)) m z (.ok false)) :
    store δ .inPlace ⟨o,3,o⟩ [x] h z (.error (.fault .typeError)) := by
  apply store_error.mpr
  refine ⟨[.assign o 0 x],.erase o 1,[.erase o 2],m,rfl,.cons first .nil,?_⟩
  rw [ArraySplice.act,ArrayMoves.rendered]
  exact ⟨_,name,ArrayMoves.update_error.mpr (.inr ⟨refused,rfl⟩)⟩

example (off : δ.sortPolicy = none) :
    ¬ Runs δ h (SortDispatch.indexed o 0 (compareObserved r cmp) .skip) z out := by
  rw [no_policy off]
  simp

example (host : Host) (opts : ScriptSyntax.Options) (initial : Realm) :
    SortDispatch.Admissible (ecmaDispatch initial opts host (some StableSort.policy))
      StableSort.policy := StableSort.admissible rfl

end Checks.ArraySorting
