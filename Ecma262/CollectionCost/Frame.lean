module

public import Ecma262.CollectionCost.Computed

@[expose] public section

namespace Ecma262.CollectionCost
open Ecma262.Runtime Enumeration

/-- Overlay one live identity on an arbitrary ambient heap. The reference
interpreter updates two other heap components at an ordinary write. Both
must be proved unchanged when updating just a collection slot. -/
def frame (h : Heap) (o : ObjectId) (c : Cell) : Heap :=
  {h with objects := fun i => if i = o then some c else h.objects i}

theorem frame_get (h : Heap) (o : ObjectId) (c : Cell) :
    (frame h o c).objects o = some c := by simp [frame]

theorem frame_same {h : Heap} {o : ObjectId} {c : Cell} (live : h.objects o = some c) :
    frame h o c = h := by
  have eq : (fun i => if i = o then some c else h.objects i) = h.objects := by
    funext i
    split
    · subst i; exact live.symm
    · rfl
  unfold frame
  rw [eq]

theorem unchanged (b : Ordinary) (ancestor : Bool) : changed ancestor b b = false := by
  rw [Bool.eq_false_iff]
  intro bad
  have test := (changed_iff _ _ _).mp bad
  simp at test
  obtain ⟨_,k,left,right⟩ := test
  rw [right] at left; contradiction

theorem frame_set (h : Heap) (o : ObjectId) {c d : Cell}
    (base : c.base = d.base) (buffer : c.buffer = d.buffer) :
    (frame h o c).set o d = frame h o d := by
  unfold Heap.set
  simp only [frame_get]
  unfold frame
  congr 1
  · exact Heap.writeGuards_unchanged o c d.base h.guards
      (fun g => by rw [base]; cases g <;> simp [Guard.write,unchanged])
  · funext i
    by_cases same : i = o
    · subst i; simp [buffer,Bool.and_not_self]
    · simp [same]
  · funext i
    split <;> simp_all

end Ecma262.CollectionCost
