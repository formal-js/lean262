import Ecma262.CollectionCost.IndexAverage
import Ecma262.CollectionCost.Index
import Ecma262.CollectionCost.IndexWeak
import Ecma262.CollectionCost.Uniform

namespace Checks.CollectionIndex
open Ecma262 Ecma262.CollectionCost Ecma262.Collections
open Ecma262.Runtime.WeakProcessing

private def neg : Value := .number .negZero
private def pos : Value := .number .zero
private def nan : Value := .number .nan
private def lone : Value := .string ⟨[0xd800],by decide⟩
private def pair : Value := .string ⟨[0xd800,0xdc00],by decide⟩

private def dirty : Entries Nat :=
  [some (neg,1),none,some (pos,2),some (nan,3),none,some (pos,4),some (nan,5)]

/-- A malformed negative-zero slot stays skipped. The two positive zeros
match either query, and deleting one exposes the next at its original slot. -/
theorem duplicates :
    let t := Index.build dirty
    let u := (t.put neg 40).2
    let d := u.delete neg
    (t.access pos).2 = some (2,2) ∧ (u.access pos).2 = some (2,40) ∧
    d.2.1 = true ∧ (d.2.2.access neg).2 = some (5,4) ∧
    ((d.2.2.delete nan).2.2.access nan).2 = some (6,5) := by
  decide +kernel

private def mixed : Entries Nat :=
  [some (lone,1),some (pair,2),some (.object ⟨7⟩,3),some (.symbol ⟨7⟩,4),some (.bigint 7,5),
   some (.number (.inf false),6),some (.number (.inf true),7),some (.boolean true,8),
   some (.undefined,9),some (.null,10),some (.number (.finite true 1),11),
   some (.number (.finite false 1),12)]

theorem kinds :
    let t := Index.build mixed
    [lone,pair,.object ⟨7⟩,.symbol ⟨7⟩,.bigint 7,.number (.inf false),.number (.inf true),
      .boolean true,.undefined,.null,.number (.finite true 1),.number (.finite false 1)].map
        (fun k => (t.access k).2.map Prod.snd) =
      (List.range 12).map (fun i => some (i+1)) := by
  decide +kernel

theorem hole_after_clear :
    let t := (Index.build dirty).clear
    let u := (t.getOrInsert neg 8).2.2
    (t.access nan) = (0,none) ∧ (u.access pos) = (1,some (7,8)) ∧
    (u.getOrInsert pos 9).2.1 = 8 ∧ (u.getOrInsert pos 9).2.2.next = 8 := by
  decide +kernel

theorem balanced_delete :
    let t := Index.build (dense () 15)
    let d := t.delete (.object ⟨7⟩)
    d.1 = 1 ∧ d.2.1 = true ∧
    d.2.2.access (.object ⟨7⟩) = (4,none) ∧
    d.2.2.access (.object ⟨8⟩) = (4,some (6,())) := by
  decide +kernel

theorem dense_probe :
    let xs := dense () 31
    let q := Value.object ⟨0⟩
    probe q xs = (31,some ()) ∧ (Index.build xs).access q = (5,some (30,())) ∧
      (Index.build xs).access (.object ⟨31⟩) = (5,none) := by
  decide +kernel

theorem reclaimed :
    let u := (Index.build mixed).reclaim [.object ⟨7⟩,.object ⟨7⟩]
    (u.access (.object ⟨7⟩)).2 = none ∧ (u.access (.symbol ⟨7⟩)).2 = some (3,4) ∧
    ((u.put (.object ⟨7⟩) 42).2.access (.object ⟨7⟩)).2 = some (12,42) := by
  decide +kernel

theorem maintained (xs : SetData) (k q : Value) (removed : Targets) :
    let t := (Index.build xs).reclaim removed
    let u := (t.delete k).2.2
    let ys := (delete k (clearEntries removed xs)).2
    let final := (u.put k ()).2
    (final.access q).2.map Prod.fst = setIndex (setAdd ys k) q ∧
      (final.access q).1 ≤ Index.ceiling (size (setAdd ys k)) := by
  have ok := ((((Index.built xs).reclaim removed).delete k).2.add k)
  exact ⟨ok.position q,ok.bound q⟩

/-- Compare the two algorithms on the very same sequence of finite
workloads used in the uniform list result. -/
def denseReads (n : Nat) : List (Index.Query Unit n) :=
  let t := Index.build (dense () n)
  (List.range n).map fun i => ⟨t,.object ⟨i⟩,.read,_,Index.built _,live () n⟩

theorem count_dense (n : Nat) : (denseReads n).length = n := by simp [denseReads]

theorem same_samples (i n : Nat) (h : i < n) :
    ((Index.build (dense () n)).access (.object ⟨i⟩)).2.map Prod.snd = some () :=
  ((Index.refines (dense () n) (.object ⟨i⟩)).1.trans
    (congrArg Prod.snd (hit () h)))

theorem different_costs : ¬Sublinear uniform ∧ Sublinear (Index.average denseReads) :=
  ⟨linear_scan,Index.sublinear denseReads⟩

end Checks.CollectionIndex
