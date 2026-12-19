module

public import Ecma262.Runtime.TypedSorting.Copy
public import Ecma262.Runtime.TypedIndex.Fixed

@[expose] public section

namespace Ecma262.Runtime.TypedSorting
open ReferenceRecords
open Ecma262.Runtime.Sort
open SortDispatch (Admissible)
open ArraySorting (Reads)
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {policy : Policy} {r initial : Realm} {h z : Heap}
  {recv cmp v : Value} {opts : ScriptSyntax.Options} {host : Host}
  {mode : Mode} {args : List Value} {fn o : ObjectId} {items : List Value}
  {f : Table} {π : Permutation items.length} {start : Heap}

theorem numbered (ordered : Stable items table π) (i j : Fin items.length)
    (left : items.get i = .number x) (right : items.get j = .number y)
    (before : rank x < rank y ∨ rank x = rank y ∧ i < j) : π.position i < π.position j := by
  rcases before with lt | ⟨eq,lt⟩
  · exact ordered.before i j (by rw [left,right,table,sign_neg]; exact lt)
  · exact ordered.tied i j lt (by rw [left,right,table,sign_zero]; exact eq)

theorem bigint (ordered : Stable items table π) (i j : Fin items.length)
    (left : items.get i = .bigint x) (right : items.get j = .bigint y)
    (before : x < y ∨ x = y ∧ i < j) : π.position i < π.position j := by
  rcases before with lt | ⟨eq,lt⟩
  · exact ordered.before i j (by rw [left,right,table,sign_neg]; exact lt)
  · exact ordered.tied i j lt (by rw [left,right,table,sign_zero]; exact eq)

theorem zeros (ordered : Stable items table π) (i j : Fin items.length)
    (left : items.get i = .number .negZero) (right : items.get j = .number .zero) :
    π.position i < π.position j := numbered ordered i j left right (.inl (by decide +kernel))

theorem nan_last (ordered : Stable items table π) (i j : Fin items.length)
    (left : items.get i = .number x) (right : items.get j = .number .nan)
    (first : x ≠ .nan ∨ i < j) : π.position i < π.position j := by
  apply numbered ordered i j left right
  cases x with
  | nan => exact .inr ⟨rfl,first.resolve_left (by simp)⟩
  | inf s => cases s <;> exact .inl (by decide +kernel)
  | finite s m =>
    have := finite_bound m
    cases s <;> left <;> simp only [rank] <;> omega

/-- The actual stable policy gives one bounded comparison trace and
one occurrence permutation. The same result works simultaneously for
every compatible comparator table. -/
theorem stable_normal (ok : operation δ StableSort.policy r mode recv cmp h z (.ok v)) :
    ∃ m st start items after history π,
      setup δ r mode recv cmp h m (.ok st) ∧
      Reads δ st.obj .readThrough 0 st.length m start items ∧
      SortDispatch.Prefix δ StableSort.policy st.obj (TypedFn.compareObserved r cmp) items start after history ∧
      2 * history.length ≤ items.length * (items.length-1) ∧
      (∀ f, Compatible δ st.obj (TypedFn.compareObserved r cmp) items start f → Stable items f π) ∧
      Writes δ r st.destination 0 (permute items π) after z ∧
      (permute items π).length = st.length ∧
      v = .object st.destination := by
  obtain ⟨m,st,start,items,after,sorted,setup,reads,sort,writes,eq⟩ := normal.mp ok
  obtain ⟨history,π,trace,stop,_,rfl⟩ := sort
  exact ⟨_,_,_,_,_,_,_,setup,reads,trace,StableSort.prefix_bound trace,
    StableSort.universally_stable trace stop,writes,(permute_length ..).trans (reads.length.2 rfl),eq⟩

/-- The final failed comparison counts toward the same bound as a
successful one. Neither further comparisons nor stores follow it. -/
theorem stable_error (bad : compared δ StableSort.policy r o cmp items start z (.error e)) :
    ∃ h history i j,
      SortDispatch.Prefix δ StableSort.policy o (TypedFn.compareObserved r cmp) items start h history ∧
      2 * (history.length+1) ≤ items.length * (items.length-1) ∧
      StableSort.policy.next o items h history = .compare i j ∧
      compare δ r cmp (items.get i) (items.get j) h z (.error e) := by
  obtain ⟨h,history,i,j,trace,request,failed⟩ := bad
  refine ⟨_,_,_,_,trace,?_,request,failed⟩
  rw [← StableSort.twice_comparisons]
  exact Nat.mul_le_mul_left 2 (StableSort.ask_bound request)

/-- A comparator may detach the buffer after collection. Every
remaining typed store converts its numeric operand, tests validity
again and returns normally without replacing the detached backing. -/
theorem detached {c backing : Cell} {view : TypedArraySlots} {b : BufferSlots} {i : Nat}
    (found : h.objects o = some c) (typed : c.typedArray = some view)
    (seen : h.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (off : b.detached = true) (fit : ∀ v ∈ items, Fits view.element v) :
    Writes δ r o i items h h := by
  induction items generalizing i with
  | nil => exact .nil
  | cons v vs ih =>
    exact .cons (invalid_ok ((TypedIndex.slots_at found typed).mpr ⟨rfl,rfl⟩)
      (fit v (.head _)) (TypedIndex.valid_detached found typed seen slot off))
      (ih (fun w mem => fit w (.tail _ mem)))

theorem sort_detached {c backing : Cell} {view : TypedArraySlots} {b : BufferSlots}
    {m : Heap} {n : Nat} {values : List Value}
    (allowed : Admissible δ policy)
    (beginSort : setup δ r .inPlace recv cmp h m (.ok ⟨o,n,o⟩))
    (read : Reads δ o .readThrough 0 n m start items)
    (done : compared δ policy r o cmp items start z (.ok values))
    (found : z.objects o = some c) (typed : c.typedArray = some view)
    (seen : z.objects view.buffer = some backing) (slot : backing.buffer = some b)
    (off : b.detached = true) (fit : ∀ v ∈ items, Fits view.element v) :
    Runs δ h (sortBuiltin r true false recv cmp) z (.ok (.object o)) := by
  change run δ _ _ _ _
  rw [body allowed]
  obtain ⟨π,rfl,_⟩ := order done
  exact normal.mpr ⟨_,_,_,_,_,_,beginSort,read,done,
    detached found typed seen slot off (permute_fits fit π),rfl⟩

def label (copy : Bool) : JSString := if copy then lit "toSorted" else lit "sort"

theorem algorithm (allowed : Admissible δ policy) (copy : Bool) :
    run δ (builtinCall r fn (.sort true copy) recv args opts) =
      operation δ policy r (if copy then .copy else .inPlace) recv (argument args 0) :=
  body allowed copy

local notation "dispatch" => ecmaDispatch initial opts host (some policy)

/-- No valid receiver, pure comparator, or consistent-comparison
assumption is required. An implementation supplies a legal scheduling
policy. All errors pass through the ordinary public-call machinery. -/
theorem installed (allowed : Admissible dispatch policy)
    (ins : TypedConstructors.Abstract r h) (copy : Bool) (recv : Value) (args : List Value) :
    ∃ fn, TypedPublic.Link r h (label copy) 1 (.sort true copy) fn ∧
      ∀ final out, Runs dispatch h (TypedPublic.publicCall r (label copy) recv args) final out ↔
        ArrayPublic.observe r fn (operation dispatch policy r
          (if copy then .copy else .inPlace) recv (argument args 0)) h final out := by
  obtain ⟨fn,link⟩ : ∃ fn, TypedPublic.Link r h (label copy) 1 (.sort true copy) fn := by
    cases copy
    · exact ins.sort
    · exact ins.sorted
  exact ⟨fn,link,fun _ _ => TypedPublic.observed ins link (algorithm allowed copy)⟩

local notation "stableDispatch" => ecmaDispatch initial opts host (some StableSort.policy)

/-- Both installed methods with the concrete verified implementation.
No policy side-condition remains. -/
theorem installed_stable (ins : TypedConstructors.Abstract r h) (copy : Bool)
    (recv : Value) (args : List Value) :
    ∃ fn, TypedPublic.Link r h (label copy) 1 (.sort true copy) fn ∧
      ∀ final out, Runs stableDispatch h (TypedPublic.publicCall r (label copy) recv args) final out ↔
        ArrayPublic.observe r fn (operation stableDispatch StableSort.policy r
          (if copy then .copy else .inPlace) recv (argument args 0)) h final out :=
  installed (StableSort.admissible rfl) ins copy recv args

/-- Installed in-place sort from an arbitrary fixed local view.
The permutation describes original occurrences, including equal
values decoded from distinct byte intervals. -/
theorem public_local {src : Realm} {b : ObjectId} {e : Buffer.Element} {n : Nat}
    {xs : Memory.Bytes} (ins : TypedConstructors.Abstract r h)
    (data : TypedConstructors.Local h src e o b n xs) (small : n < 2^53) :
    ∃ z ys items π,
      Runs stableDispatch h (TypedPublic.publicCall r (lit "sort") (.object o) [])
        z (.ok (.object o)) ∧
      TypedConstructors.Local z src e o b n ys ∧ items.length = n ∧
      (∀ j v, items[j]? = some v → Decoded host.agent e xs j v) ∧
      Stable items table π ∧ Encoded host.agent e (permute items π) ys := by
  obtain ⟨fn,link,pub⟩ :=
    installed_stable (host := host) (initial := initial) (opts := opts) ins false (.object o) []
  have entered : TypedConstructors.Local (WeakConstructors.enter h r fn) src e o b n xs :=
    ⟨data.distinct,data.view,data.backing,data.count⟩
  obtain ⟨last,ys,values,π,go,final,len,read,ordered,encoded⟩ :=
    local_default (host := host) (initial := initial) (opts := opts) entered small r
  refine ⟨{last with contexts := h.contexts},ys,values,π,?_,
    ⟨final.distinct,final.view,final.backing,final.count⟩,len,read,ordered,encoded⟩
  apply (pub _ _).mpr
  refine ⟨last,?_,rfl⟩
  change run stableDispatch _ _ _ _ at go
  rw [body (StableSort.admissible rfl)] at go
  exact go

end Ecma262.Runtime.TypedSorting
