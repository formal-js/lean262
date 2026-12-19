module

public import Ecma262.Runtime.ArraySorting.Execution

@[expose] public section

namespace Ecma262.Runtime.ArraySorting
open ReferenceRecords
open Ecma262.Runtime.Sort
open SortDispatch (Admissible)
open StandardConstructors.Generic (catalog)
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {policy : Policy} {r initial : Realm} {h z : Heap}
  {recv cmp v : Value} {opts : ScriptSyntax.Options} {host : Host}
  {mode : Mode} {args : List Value} {fn o : ObjectId} {items : List Value}
  {f : Table} {π : Permutation items.length} {start : Heap}

/-- Occurrence-level order of undefined and holes. A compatible
ordering puts every defined element before undefined and preserves
the original order of multiple undefined values. Holes are excluded
from the sorted list in skip mode. -/
theorem undefined_last (table : Compatible δ o (compareObserved r cmp) items start f)
    (ordered : Stable items f π) (i j : Fin items.length)
    (undef : items.get j = .undefined) :
    (items.get i ≠ .undefined ∨ i < j) → π.position i < π.position j := by
  intro before
  have answers := table.returns _ .initial _ (items.get_mem i) _ (items.get_mem j)
  rw [undef] at answers
  by_cases first : items.get i = .undefined
  · rw [first] at answers
    obtain ⟨obs,eq,num⟩ := answers start (.ok ⟨.zero,none⟩) (by
      change run δ _ _ _ _
      rw [compare_eq,comparison,ite_eq_left ⟨rfl,rfl⟩]
      exact ⟨rfl,rfl⟩)
    cases eq
    apply ordered.tied i j (before.resolve_left (fun h => h first))
    rw [first,undef,← num]
    rfl
  · obtain ⟨obs,eq,num⟩ := answers start (.ok ⟨Number.one.unaryMinus,none⟩) (by
      change run δ _ _ _ _
      simp only [compare_eq,comparison,first,false_and,ite_false,ite_true]
      exact ⟨rfl,rfl⟩)
    cases eq
    apply ordered.before
    rw [undef,← num]
    unfold neg; decide +kernel

/-- Apart from the early return of a short in-place receiver, the actual
stable policy gives one bounded comparison trace and one occurrence
permutation. The same result works simultaneously for every compatible
comparator table. -/
theorem stable_normal (ok : operation δ StableSort.policy r mode recv cmp h z (.ok v)) :
    (∃ st, setup δ r mode recv cmp h z (.ok st) ∧ mode.returnsEarly st.length = true ∧
      v = .object st.obj) ∨
    ∃ m st start items after history π,
      setup δ r mode recv cmp h m (.ok st) ∧ mode.returnsEarly st.length = false ∧
      Reads δ st.obj mode.holes 0 st.length m start items ∧
      SortDispatch.Prefix δ StableSort.policy st.obj (compareObserved r cmp) items start after history ∧
      2 * history.length ≤ items.length * (items.length-1) ∧
      (∀ f, Compatible δ st.obj (compareObserved r cmp) items start f → Stable items f π) ∧
      ArraySplice.Prefix δ (writes st (permute items π) mode) after z ∧
      (writes st (permute items π) mode).map destination = List.range' 0 st.length ∧
      v = .object st.destination := by
  rcases normal.mp ok with early | ⟨m,st,start,items,after,sorted,setup,long,reads,sort,writes,eq⟩
  · exact .inl early
  have layout := (positions setup reads sort).2.2.2.2
  obtain ⟨_,_,trace,bound,rfl,stable⟩ := concrete sort
  exact .inr ⟨_,_,_,_,_,_,_,setup,long,reads,trace,bound,stable,writes,layout,eq⟩

def label (copy : Bool) : JSString := if copy then lit "toSorted" else lit "sort"

theorem listed (copy : Bool) : (label copy,1,.sort false copy) ∈ catalog := by
  apply List.mem_append_right
  cases copy
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

theorem algorithm (allowed : Admissible δ policy) (copy : Bool) :
    run δ (builtinCall r fn (.sort false copy) recv args opts) =
      operation δ policy r (if copy then .copy else .inPlace) recv (argument args 0) :=
  body allowed copy

local notation "dispatch" => ecmaDispatch initial opts host (some policy)

/-- No array receiver, pure comparator, or consistent-comparison
assumption is required. An implementation supplies a legal scheduling
policy. All errors pass through the ordinary public-call machinery. -/
theorem installed (allowed : Admissible dispatch policy)
    (ins : Flatten.Installed r h) (copy : Bool) (recv : Value) (args : List Value) :
    ∃ fn, Flatten.Link r h (label copy) 1 (.sort false copy) fn ∧
      ∀ final out, Runs dispatch h (Flatten.publicCall r (label copy) recv args) final out ↔
        ArrayPublic.observe r fn (operation dispatch policy r
          (if copy then .copy else .inPlace) recv (argument args 0)) h final out := by
  obtain ⟨fn,link⟩ := ins.methods _ _ _ (listed copy)
  exact ⟨fn,link,fun _ _ => ArrayPublic.observed ins link (algorithm allowed copy)⟩

local notation "stableDispatch" => ecmaDispatch initial opts host (some StableSort.policy)

/-- Both installed methods with the concrete verified implementation.
No policy side-condition remains. -/
theorem installed_stable (ins : Flatten.Installed r h) (copy : Bool)
    (recv : Value) (args : List Value) :
    ∃ fn, Flatten.Link r h (label copy) 1 (.sort false copy) fn ∧
      ∀ final out, Runs stableDispatch h (Flatten.publicCall r (label copy) recv args) final out ↔
        ArrayPublic.observe r fn (operation stableDispatch StableSort.policy r
          (if copy then .copy else .inPlace) recv (argument args 0)) h final out :=
  installed (StableSort.admissible rfl) ins copy recv args

end Ecma262.Runtime.ArraySorting
