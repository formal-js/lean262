module

public import Ecma262.Runtime.DataBlocks.Local

@[expose] public section

namespace Ecma262.Runtime.LocalBytes
open Memory (Bytes)
open DataBlocks

/-- Record the exact byte payload of each local write, after numeric
conversion and the choice of byte order. -/
structure Edit where
  offset : Nat
  bytes : Bytes

def applyEdits (s : LocalBytes) (edits : List Edit) : LocalBytes :=
  edits.foldl (fun acc e => acc.replace e.offset e.bytes) s

/-- Independent single-location interpretation. The latest covering write
wins even if it overlaps just part of an earlier element. -/
def observe (k : Nat) (initial : Option (Fin 256)) (edits : List Edit) :=
  edits.foldl (fun current e =>
    if e.offset ≤ k ∧ k < e.offset + e.bytes.length then e.bytes[k-e.offset]? else current) initial

theorem in_order (s : LocalBytes) (edits : List Edit)
    (legal : ∀ e ∈ edits, e.offset + e.bytes.length ≤ s.length) :
    (s.applyEdits edits).length = s.length ∧
    ∀ k, (s.applyEdits edits).view[k]? = observe k (s.view[k]?) edits := by
  induction edits generalizing s with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons first more ih =>
    let next := s.replace first.offset first.bytes
    have valid : first.offset + first.bytes.length ≤ s.view.length := legal first (.head _)
    have size : next.length = s.length := replace_length valid
    have later : ∀ e ∈ more, e.offset + e.bytes.length ≤ next.length := by
      intro e mem
      rw [size]
      exact legal e (.tail _ mem)
    obtain ⟨same,reads⟩ := ih next later
    refine ⟨same.trans size,fun k => ?_⟩
    have changed : next.view[k]? = _ := at_byte valid k
    exact (reads k).trans (congrArg (fun value => observe k value more) changed)

/-- Whole-block equality is stronger than agreement at in-range offsets.
This includes the behavior of the underlying list operation on arbitrary
payloads, independent of the runtime's bounds checks. -/
theorem as_list (s : LocalBytes) (edits : List Edit) :
    (s.applyEdits edits).view =
    edits.foldl (fun acc e => replaceBytes acc e.offset e.bytes) s.view := by
  induction edits generalizing s with
  | nil => rfl
  | cons head more ih => exact ih (s.replace head.offset head.bytes)

theorem read_after (s : LocalBytes) (edits : List Edit) (i n : Nat) :
    (s.applyEdits edits).slice i n =
      DataBlocks.slice (edits.foldl (fun acc e => replaceBytes acc e.offset e.bytes) s.view) i n := by
  rw [← as_list]
  rfl

end Ecma262.Runtime.LocalBytes
