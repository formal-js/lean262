import Ecma262.CollectionCost.Ordered

namespace Checks.CollectionOrdered
open Ecma262 Ecma262.CollectionCost Ecma262.Collections Ecma262.Runtime.ContainerIterators

private def x := Value.bigint 4
private def y := Value.symbol ⟨4⟩
private def z := Value.object ⟨4⟩
private def pos := Value.number .zero
private def neg := Value.number .negZero
private def nan := Value.number .nan

private def initial : MapData :=
  [none,some (x,.null),none,some (y,.null),none,some (z,.null)]

private def batches : List (List (Edit Value)) :=
  [[],[.delete y,.insert z (.bigint 3),.delete x,.insert x (.bigint 9)],[],
    [.clear,.insert neg nan],[],[.insert y (.boolean false)]]

/-- Delete past and future entries, overwrite a not-yet-visited slot,
reinsert a visited key, and observe a post-clear insertion. After exhaustion,
a further insertion is live but cannot restart the cursor. -/
theorem mixed :
    let r := (Ordered.ofEntries initial).rounds (.active 0) batches
    r.1 = [some (x,.null),some (z,.bigint 3),some (x,.bigint 9),some (pos,nan),none,none] ∧
    r.2.1 = .finished ∧ r.2.2.live = 2 ∧ r.2.2.index.next = 9 ∧
    r.2.2.next (.active 8) = (some (y,.boolean false),.active 9) := by
  decide +kernel

theorem setPositions :
    let s := Ordered.ofEntries ([some (pos,()),none,some (nan,()),some (pos,())] : SetData)
    let u := (s.remove neg).2
    s.next (.active 0) = (some (pos,()),.active 1) ∧
    u.next (.active 0) = (some (nan,()),.active 3) ∧
    (u.put neg ()).next (.active 3) = (some (pos,()),.active 4) ∧
    (u.put neg ()).index.next = 4 := by
  decide +kernel

theorem reserve :
    let t := Ordered.ofEntries initial
    let a := t.reserve y (.bigint 8)
    let b := a.2.reserve neg (.bigint 9)
    a.1 = .null ∧ a.2.index.next = 6 ∧ b.1 = .bigint 9 ∧
      b.2.next (.active 6) = (some (pos,.bigint 9),.active 7) ∧
      (b.2.reserve pos .null).1 = .bigint 9 := by
  decide +kernel

theorem comparisonCount :
    let t := Ordered.ofEntries (dense () 15)
    let u := (t.erase (.object ⟨7⟩)).2.2
    (t.step (.active 0)).1 ≤ Index.ceiling 15 ∧
    (t.erase (.object ⟨7⟩)).1 ≤ 2 * Index.ceiling 15 ∧
    u.next (.active 7) = (some (.object ⟨6⟩,()),.active 9) ∧
    t.next (.active 7) = (some (.object ⟨7⟩,()),.active 8) := by
  decide +kernel

theorem sparse (n : Nat) (k : Value) (v : Value) :
    let s := Ordered.ofEntries (List.replicate n none : MapData)
    (s.clear.put k v).step (.active 0) = (1,some (canon k,v),.active (n+1)) := by
  intro s
  rw [Ordered.clear_insert s k v 0 (Nat.zero_le _),s.indexed.length]
  simp [s,Ordered.view_ofEntries]

theorem sameTrace :
    let t := (Ordered.ofEntries initial).rounds (.active 0) batches
    (t.1,t.2.1,t.2.2.view) = Ordered.listRounds initial (.active 0) batches := by
  simpa only [Ordered.view_ofEntries] using
    Ordered.rounds_eq (Ordered.ofEntries initial) (.active 0) batches

end Checks.CollectionOrdered
