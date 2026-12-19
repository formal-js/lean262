module

public import Ecma262.CollectionCost.GroupingCostAverage
public import Ecma262.CollectionCost.GroupingCostPrefix

@[expose] public section

namespace Ecma262.CollectionCost.GroupingCost
open Collections Grouping Ecma262.Runtime
open CollectionKeys.Grouping (asEntries)

variable {r caller : Realm} {h f target : Heap} {rows : Rows} {gs : Output}
  {xs : MapData} {o fn : ObjectId} {v recv : Value} {args : List Value}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch caller opts host policy

theorem gathered_exact (rows : Rows) : ordered (gather rows).2 = expected rows := by
  rw [gathered]
  apply exact_groups (valid rows) (keys rows)
  intro q
  simpa only [finish_empty,show asEntries [] = [] from rfl,lookup,Option.getD_none,List.nil_append]
    using stable Grouping.empty rows q

/-- The output data supply the actual payloads for the measured writes.
Every entry is an object, and there are no hole records. -/
theorem payloads (placed : Placed r f gs xs) :
    ∃ pairs : Rows, xs = pairs.map some ∧ ∀ k v, (k,v) ∈ pairs → ∃ a, v = .object a := by
  induction placed with
  | nil => exact ⟨[],rfl,by simp⟩
  | @cons gs xs k vs a c found array distinct tail ih =>
    obtain ⟨pairs,rfl,objects⟩ := ih
    refine ⟨(k,.object a)::pairs,rfl,?_⟩
    intro j v mem
    rcases List.mem_cons.mp mem with eq|mem
    · cases eq; exact ⟨a,rfl⟩
    · exact objects j v mem

structure Certificate (r : Realm) (target f : Heap) (o : ObjectId) (s : Schedule) : Prop where
  storage : ∃ c, f.objects o = some c ∧ c.mapStorage = some (Storage.store (publishAll s.pairs).2)
  orderedArrays : Placed r f (ordered (gather s.rows).2) (publishAll s.pairs).2.view
  freshArrays : ∀ k v, (k,v) ∈ s.pairs → ∃ a, v = .object a ∧ target.objects a = none
  firstWrites : FreshWrites (start Value) s.pairs
  processed : mass (ordered (gather s.rows).2) = s.rows.length
  groups : (gather s.rows).2.live = s.size
  mapSize : (publishAll s.pairs).2.live = s.size
  smaller : s.size ≤ s.rows.length
  bound : s.comparisons ≤ (3 * s.rows.length + 2 * s.size) * Index.ceiling s.size

theorem certify {c : Cell} (found : f.objects o = some c) (slot : c.mapData = some xs)
    (names : CollectionKeys.keys xs = order rows)
    (placed : Placed r f (expected rows) xs)
    (fresh : ∀ k arr, some (k,.object arr) ∈ xs → target.objects arr = none) :
    ∃ s : Schedule, s.rows = rows ∧ Certificate r target f o s := by
  obtain ⟨pairs,rfl,objects⟩ := payloads placed
  let s : Schedule := ⟨rows,pairs,(pair_keys pairs).symm.trans names⟩
  refine ⟨s,rfl,⟨⟨c,found,?_⟩,?_,?_,s.fresh,mass_gathered _,?_,?_,s.smaller,s.bound⟩⟩
  · unfold Cell.mapData at slot
    obtain ⟨store,eq,view⟩ := Option.map_eq_some_iff.mp slot
    rw [eq]
    exact congrArg some (Storage.ext (view.trans (published_view pairs).symm))
  · rw [gathered_exact,published_view]; exact placed
  · intro k v seen
    obtain ⟨a,rfl⟩ := objects k v seen
    exact ⟨a,rfl,fresh k a (List.mem_map_of_mem seen)⟩
  · rw [live,s.count]
  · rw [(publishAll s.pairs).2.count,published_view,CollectionKeys.size_keys,
      pair_keys,List.length_map]; rfl

/-- A trace of the actual dispatch body yields the measured schedule. The
constructor condition concerns only the post-callback intrinsic slot. As
in Grouping.result, no callback purity or heap preservation is assumed. -/
theorem builtin (run : Runs dispatch h (builtinCall r fn .mapGroupBy recv args opts) f (.ok v)) :
    ∃ first it rows after target o,
      Runs dispatch h (acquire r (argument args 0) (argument args 1)) first (.ok it) ∧
      Trace dispatch r it (argument args 1) first 0 after rows ∧
      rows.length < 2^53-1 ∧
      Runs dispatch after (construct r.mapConstructor) target (.ok o) ∧
      v = .object o ∧
      (∀ c, after.objects r.mapConstructor = some c → CollectionInstances.Installed .map r c →
        ∃ s : Schedule, s.rows = rows ∧ Certificate r target f o s) := by
  rw [selected] at run
  obtain ⟨first,it,rows,after,target,o,acquired,trace,made,answer,observed⟩ := result run
  refine ⟨first,it,rows,after,target,o,acquired,trace,by simpa using trace.limit,made,answer,?_⟩
  intro c live ins
  obtain ⟨_,_,found,slot,names,placed,fresh⟩ := observed c live ins
  exact certify found slot names placed fresh

end Ecma262.CollectionCost.GroupingCost
