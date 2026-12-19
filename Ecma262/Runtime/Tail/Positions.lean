module

public import Ecma262.Runtime.Tail.Forward
public import Ecma262.Runtime.StrictMode.Traversal

@[expose] public section

namespace Ecma262.Runtime.Tail
open Grammar AnnexC
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

def gather (node : Node) (below : List (List (List Nat))) :=
  (if invokes node then [[]] else []) ++
    below.zipIdx.flatMap fun ⟨paths,i⟩ => paths.map (i :: ·)

def calls (x : Node) := x.fold gather

theorem calls_eq (x : Node) : calls x = gather x (x.children.map calls) := by
  cases x <;> simp only [calls,Node.fold,Node.children,Supplemental.fold_children,List.map_nil] <;> rfl

theorem mem_calls {x : Node} {path : List Nat} :
    path ∈ calls x ↔ (occurrence x path).any invokes = true := by
  induction path generalizing x with
  | nil =>
    rw [calls_eq,gather]
    cases h : invokes x <;> simp [occurrence,Option.any,h]
  | cons i path ih =>
    rw [calls_eq,gather,List.mem_append]
    have skip : i::path ∉ (if invokes x then [[]] else []) := by split <;> simp
    rw [or_iff_right skip,List.mem_flatMap]
    constructor
    · rintro ⟨⟨paths,j⟩,whereAt,yes⟩
      obtain ⟨p,hit,eq⟩ := List.mem_map.mp yes
      cases eq
      have slot := List.mem_zipIdx_iff_getElem?.mp whereAt
      rw [List.getElem?_map] at slot
      cases h : x.children[i]? <;> simp [h] at slot
      subst paths
      simpa [occurrence,h] using ih.mp hit
    · intro found
      cases h : x.children[i]? <;> simp [occurrence,h] at found
      rename_i y
      refine ⟨(calls y,i),List.mem_zipIdx_iff_getElem?.mpr ?_,List.mem_map.mpr ⟨path,ih.mpr found,rfl⟩⟩
      simp [h]

def positions (origin : StrictOrigin) (x : Node) :=
  (calls x).filter (isInTailPosition origin x)

theorem forward_invokes {parent : Option NT} {x : Node} {seed : Bool} {path : List Nat}
    (yes : forward parent x seed path = true) : (occurrence x path).any invokes = true := by
  induction path generalizing parent x seed with
  | nil => exact (Bool.and_eq_true_iff.mp yes).2
  | cons i path ih =>
    cases hit : x.children[i]? <;> simp [forward,hit] at yes
    simpa [occurrence,hit] using ih yes

theorem positions_iff (origin : StrictOrigin) (x : Node) (path : List Nat) :
    path ∈ positions origin x ↔ isInTailPosition origin x path = true := by
  rw [positions,List.mem_filter,mem_calls]
  exact ⟨And.right,fun h => ⟨forward_invokes ((isInTailPosition_iff ..).mp h).2,h⟩⟩

end Ecma262.Runtime.Tail
