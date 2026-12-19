import Ecma262.Runtime.ArrayMethods

namespace Checks.ArrayMethods
open Ecma262 Ecma262.Runtime
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- An array of length one with no indexed properties and a null prototype. -/
def sparse : Cell := {base := arrayBase none 1,flavor := .array}

variable {h : Heap} {obj : ObjectId} (r : Realm)
  (live : h.objects obj = some sparse)

theorem zero_string : Number.ToString (Number.ofInt 0) decimal (lit "0") := by rfl

include live in
theorem length_one : Executes (objectDispatch r) h
    (.invoke obj (.get lengthKey (.object obj))) h (.ok (.number Number.one)) := by
  refine .invoke live (body := ordinaryGet obj lengthKey (.object obj)) rfl ?_
  exact .step (.invoke live (body := .done (sparse.base.own lengthKey)) rfl .done) .done

theorem one_length : interpret (toLength r.options (.number Number.one)) =
    Program.done Number.one := by
  change Program.done (Number.ofInt ((Extended.finite Number.one.intForBits).clamp (2^53 - 1))) = _
  rw [show Number.ofInt ((Extended.finite Number.one.intForBits).clamp (2^53 - 1)) =
    Number.one by decide]

theorem start_zero (n : Nat) : ArrayFn.clamped r .undefined n = .done 0 := by
  simp [ArrayFn.clamped, toClampedIndex, toAbsoluteIndex, toIntegerOrInfinity, toNumber,
    toPrimitive, numberOf, Number.intForBits, pure, bind, Eval.bind, Extended.clamp, interpret]

include live in
theorem snapshot : Runs (objectDispatch r) h (ArrayFn.receiver r (.object obj)) h (.ok (obj,1)) := by
  simp only [ArrayFn.receiver,lengthOfArrayLike,bind,toObject,Program.done,Program.bind,
    Runtime.get,invoke,Program.issue]
  refine .step (length_one r live) ?_
  simp only [Program.bind,one_length]
  exact .done

include live in
theorem no_zero : Executes (objectDispatch r) h (.invoke obj (.has (key "0"))) h (.ok false) := by
  refine .invoke live (body := ordinaryHas obj (key "0")) rfl ?_
  refine .step (.invoke live (body := .done none) rfl .done) ?_
  exact .step (.invoke live (body := .done none) rfl .done) .done

include live in
theorem read_zero : Executes (objectDispatch r) h
    (.invoke obj (.get (key "0") (.object obj))) h (.ok .undefined) := by
  refine .invoke live (body := ordinaryGet obj (key "0") (.object obj)) rfl ?_
  refine .step (.invoke live (body := .done none) rfl .done) ?_
  exact .step (.invoke live (body := .done none) rfl .done) .done

include live in
theorem includes_hole : Runs (objectDispatch r) h
    (arrayMethod r .includes (.object obj) [.undefined]) h (.ok (.boolean true)) := by
  simp only [arrayMethod,ArrayFn.includes,Std.Legacy.Range.forIn_eq_forIn_range']
  apply Runs.bind_normal (snapshot r live)
  simp only [argument, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none, start_zero,
    Nat.one_ne_zero, ↓reduceIte, bind, Program.done, Program.bind]
  refine .step (.format zero_string) ?_
  refine .step (read_zero r live) ?_
  exact .done

include live in
theorem indexOf_skips_hole : Runs (objectDispatch r) h
    (arrayMethod r .indexOf (.object obj) [.undefined]) h (.ok (.number (Number.ofInt (-1)))) := by
  simp only [arrayMethod,ArrayFn.indexOf,Std.Legacy.Range.forIn_eq_forIn_range']
  apply Runs.bind_normal (snapshot r live)
  simp only [argument, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none, start_zero,
    Nat.one_ne_zero, ↓reduceIte, bind, Program.done, Program.bind]
  refine .step (.format zero_string) ?_
  refine .step (no_zero r live) ?_
  exact .done

include live in
theorem reduce_missing_initial (backwards : Bool) (fn : Value) :
    Runs (objectDispatch r) h (ArrayFn.reducePresent obj 1 backwards fn none) h
      (.error (.fault .typeError)) := by
  simp only [ArrayFn.reducePresent, Std.Legacy.Range.forIn_eq_forIn_range']
  cases backwards <;> refine .step (.format zero_string) ?_ <;> refine .step (no_zero r live) ?_ <;> exact .done

include live in
theorem reduce_supplied_initial (backwards : Bool) (fn init : Value) :
    Runs (objectDispatch r) h (ArrayFn.reducePresent obj 1 backwards fn (some init)) h
      (.ok init) := by
  simp only [ArrayFn.reducePresent, Std.Legacy.Range.forIn_eq_forIn_range']
  cases backwards <;> refine .step (.format zero_string) ?_ <;> refine .step (no_zero r live) ?_ <;> exact .done

theorem splice_omitted (n : Nat) : ArrayFn.spliceCounts r n [] = .done (0,0) := by
  simp [ArrayFn.spliceCounts, ArrayFn.clamped, argument, toClampedIndex,
    toAbsoluteIndex, toIntegerOrInfinity, toNumber, toPrimitive, numberOf, Number.intForBits,
    pure, bind, Eval.bind, Extended.clamp, interpret, Program.done, Program.bind]

theorem splice_supplied_undefined (n : Nat) :
    ArrayFn.spliceCounts r n [.undefined] = .done (0,n) := by
  simp [ArrayFn.spliceCounts, ArrayFn.clamped, argument, toClampedIndex,
    toAbsoluteIndex, toIntegerOrInfinity, toNumber, toPrimitive, numberOf, Number.intForBits,
    pure, bind, Eval.bind, Extended.clamp, interpret, Program.done, Program.bind]

theorem splice_supplied_count_undefined (n : Nat) :
    ArrayFn.spliceCounts r n [.undefined,.undefined] = .done (0,0) := by
  simp [ArrayFn.spliceCounts, ArrayFn.clamped, argument, toClampedIndex,
    toAbsoluteIndex, toIntegerOrInfinity, toNumber, toPrimitive, numberOf, Number.intForBits,
    pure, bind, Eval.bind, Extended.clamp, interpret, Program.done, Program.bind]

def target (n : Nat) : Cell := {base := arrayBase (some r.arrayProto) n,flavor := .array}

variable {out cb : ObjectId} {f : Cell} (fresh : h.objects out = none)
  (present : h.objects cb = some f) (callable : f.callable = true)

include live fresh in
theorem source_after_alloc (n : Nat) : (h.set out (target r n)).objects obj = some sparse := by
  have ne : obj ≠ out := by
    intro eq
    rw [eq,fresh] at live
    contradiction
  rw [Heap.get_other _ _ _ _ ne, live]

include live fresh in
theorem default_species (n : Nat) (bound : n ≤ 4294967295) :
    Runs (objectDispatch r) h (arraySpeciesCreate r obj n)
      (h.set out (target r n)) (.ok out) := by
  refine .step (.invoke live (body := .done true) rfl .done) ?_
  refine .step (.invoke live (h' := h) (result := .ok .undefined) (body := ordinaryGet obj (key "constructor") (.object obj)) rfl ?_) ?_
  · refine .step (.invoke live (body := .done none) rfl .done) ?_
    exact .step (.invoke live (body := .done none) rfl .done) .done
  · have allocates : arrayCreate r n = alloc (target r n) := by
      simp [arrayCreate, Nat.not_lt.mpr bound,target]
    change Runs _ _ (arrayCreate r n) _ _
    rw [allocates]
    exact .step (.alloc fresh) .done

include live fresh present callable in
theorem map_preserves_hole :
    Runs (objectDispatch r) h (arrayMethod r .map (.object obj) [.object cb])
      (h.set out (target r 1)) (.ok (.object out)) := by
  simp only [arrayMethod,ArrayFn.map,Std.Legacy.Range.forIn_eq_forIn_range']
  apply Runs.bind_normal (snapshot r live)
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  apply Runs.bind_normal (default_species r live fresh 1 (by decide))
  refine .step (.format zero_string) ?_
  refine .step (no_zero r (source_after_alloc r live fresh 1)) ?_
  exact .done

include live fresh present callable in
theorem filter_removes_hole :
    Runs (objectDispatch r) h (arrayMethod r .filter (.object obj) [.object cb])
      (h.set out (target r 0)) (.ok (.object out)) := by
  simp only [arrayMethod,ArrayFn.filter,Std.Legacy.Range.forIn_eq_forIn_range']
  apply Runs.bind_normal (snapshot r live)
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  apply Runs.bind_normal (default_species r live fresh 0 (by decide))
  refine .step (.format zero_string) ?_
  refine .step (no_zero r (source_after_alloc r live fresh 0)) ?_
  exact .done

include live present callable in
theorem forEach_skips_hole :
    Runs (objectDispatch r) h (arrayMethod r .forEach (.object obj) [.object cb]) h
      (.ok .undefined) := by
  simp only [arrayMethod,ArrayFn.forEach,Std.Legacy.Range.forIn_eq_forIn_range']
  apply Runs.bind_normal (snapshot r live)
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  refine .step (.format zero_string) ?_
  refine .step (no_zero r live) ?_
  exact .done

/- Use a proxy revoker as the predicate to make the callback observable.
FindIndex reads the absent property as undefined and still invokes the
revoker. The undefined returned by the callback is falsy. -/
include live present callable in
theorem findIndex_visits_hole {proxy : ObjectId} {p : Cell}
    (revoker : f.flavor = .revoker (some proxy)) (distinct : proxy ≠ cb)
    (existsProxy : h.objects proxy = some p) :
    let h' := h.set cb {f with flavor := .revoker none}
    Runs (objectDispatch r) h (arrayMethod r .findIndex (.object obj) [.object cb])
      (h'.set proxy {p with flavor := .proxy none}) (.ok ArrayFn.missingIndex) := by
  intro h'
  have after : h'.objects proxy = some p := by
    unfold h'
    rw [Heap.get_other _ _ _ _ distinct, existsProxy]
  simp only [arrayMethod,ArrayFn.find,ArrayFn.findViaPredicate,Std.Legacy.Range.forIn_eq_forIn_range']
  apply Runs.bind_normal (snapshot r live)
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  refine .step (.format zero_string) ?_
  refine .step (read_zero r live) ?_
  refine .step (.read present) ?_
  simp only [Program.bind,callable]
  refine .step (.invoke present (body := revoke cb f (some proxy))
    ?_ (.step (.write present) (.step (.read after) (.step (.write after) .done)))) .done
  simp [objectDispatch,revoker,revokerBody]

theorem reverseCount_negative (n : Nat) (z : Int) (negative : z < 0) :
    ArrayFn.reverseCount n (.finite z) = 0 := by
  simp [ArrayFn.reverseCount, show (z + 1).toNat = 0 by omega]

theorem reverseCount_in_bounds (n i : Nat) (inside : i < n) :
    ArrayFn.reverseCount n (.finite i) = i + 1 := by
  simp only [ArrayFn.reverseCount]
  omega

theorem reverseCount_past_end (n i : Nat) (past : i ≥ n) :
    ArrayFn.reverseCount n (.finite i) = n := by
  simp only [ArrayFn.reverseCount]
  omega

theorem flatten_finished (dest next : Nat) (o : ObjectId) (depth : ArrayFn.Depth)
    (mapper : Option (Value × Value)) (past : next ≥ dest) :
    ArrayFn.flattenStep r o (k,[⟨obj,dest,depth,mapper,next⟩]) = .done (.inl (k,[])) := by
  simp [ArrayFn.flattenStep,past]
  rfl

end Checks.ArrayMethods
