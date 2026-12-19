module

public import Ecma262.CollectionCost.GroupingTrace
public import Ecma262.Runtime.ObjectGrouping.Arrays

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.CollectionCost.Grouping
open Collections Ecma262.Runtime
open CollectionKeys (normal Valid)
open CollectionKeys.Grouping (asEntries)

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {cb items v : Value}
  {h f : Heap} {rows : Rows} {gs : Output} {xs : MapData} {o : ObjectId} {c : Cell}

def emit (r : Realm) (o : ObjectId) (gs : Output) : Program Value := do
  for (k,vs) in gs do
    let elements ← createArrayFromList r vs
    writeMap o ((← mapEntries o) ++ [some (k,.object elements)])
  return .object o

theorem emit_cons (r : Realm) (o : ObjectId) (k : Value) (vs : List Value) (gs : Output) :
    emit r o ((k,vs)::gs) = Program.bind (createArrayFromList r vs) fun arr =>
      Program.bind (mapEntries o) fun ys =>
      Program.bind (writeMap o (ys ++ [some (k,.object arr)])) fun _ => emit r o gs := by
  simp only [emit,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

/-- In output order, each group is represented by a different array.
The array descriptors, prototype, length and every indexed value are
those of CreateArrayFromList, including indices beyond the array limit. -/
inductive Placed (r : Realm) (f : Heap) : Output → MapData → Prop where
  | nil : Placed r f [] []
  | cons {gs : Output} {xs : MapData} {k : Value} {vs : List Value} {arr : ObjectId} {a : Cell}
      (found : f.objects arr = some a) (array : ObjectGrouping.ArrayData r vs a)
      (distinct : ∀ j, some (j,.object arr) ∉ xs)
      (tail : Placed r f gs xs) :
      Placed r f ((k,vs)::gs) (some (k,.object arr)::xs)

theorem Placed.keys (ok : Placed r f gs xs) :
    CollectionKeys.keys xs = gs.map Prod.fst := by
  induction ok with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg (List.cons _) ih

private theorem install {k : Value} {arr : ObjectId} {more : Program Value}
    (live : h.objects o = some c) (slot : c.mapData = some xs) :
    Runs δ h (Program.bind (mapEntries o) fun ys =>
      Program.bind (writeMap o (ys ++ [some (k,.object arr)])) fun _ => more) f (.ok v) ↔
    Runs δ (h.set o {c with mapStorage := some (.load (xs ++ [some (k,.object arr)]))})
      more f (.ok v) := by
  simp only [mapEntries,writeMap,Bind.bind,Program.bind_assoc,CollectionKeys.Methods.read_at live,
    slot,show ∀ x : MapData, pure x = (Program.done x : Program MapData) from fun _ => rfl,
    CollectionKeys.Methods.done_bind,CollectionKeys.Methods.write_at live]

theorem emit_result (arrays : TemplateAudit.Arrays δ) (live : h.objects o = some c)
    (slot : c.mapData = some xs) (bound : ∀ k vs, (k,vs) ∈ gs → vs.length < 2^53)
    (run : Runs δ h (emit r o gs) f (.ok v)) :
    v = .object o ∧
    (∀ j d, j ≠ o → h.objects j = some d → f.objects j = some d) ∧
    ∃ ys d, f.objects o = some d ∧ d.mapData = some (xs ++ ys) ∧
      Placed r f gs ys ∧ ∀ k arr, some (k,.object arr) ∈ ys → h.objects arr = none := by
  induction gs generalizing h c xs with
  | nil =>
    change Runs δ h (.endWith (.ok (.object o))) f (.ok v) at run
    cases run
    exact ⟨rfl,fun _ _ _ e => e,[],c,live,by simpa using slot,.nil,by simp⟩
  | cons kv gs ih =>
    obtain ⟨k,vs⟩ := kv
    rw [emit_cons] at run
    obtain ⟨m,a,made,later⟩ := normal run
    obtain ⟨arr,fresh,eq,_,⟨d,loaded,good⟩,others⟩ :=
      (ObjectGrouping.array_iff arrays (bound k vs (by simp))).mp made
    cases eq
    have ne : o ≠ a := by rintro rfl; rw [live] at fresh; contradiction
    have present := (others o ne).trans live
    have next := (install present slot).mp later
    let entry := some (k,Value.object a)
    let new := {c with mapStorage := some (Storage.load (xs ++ [entry]))}
    have slot' : new.mapData = some (xs ++ [entry]) := by
      simp [new,Cell.mapData,Storage.view_load]
    obtain ⟨value,kept,ys,last,found,updated,placed,unused⟩ := ih
      (Heap.get_set m o new) slot' (fun j ws mem => bound j ws (List.mem_cons_of_mem _ mem)) next
    have still := (Heap.get_other m o a new ne.symm).trans loaded
    refine ⟨value,?_,entry::ys,last,found,by simpa using updated,
      .cons (kept a d ne.symm still) good ?_ placed,?_⟩
    · intro j p diff old
      have neq : j ≠ a := by rintro rfl; rw [old] at fresh; contradiction
      exact kept j p diff ((Heap.get_other m o j new diff).trans ((others j neq).trans old))
    · intro j present
      have un := unused j a present
      rw [still] at un; contradiction
    · intro j b mem
      rcases List.mem_cons.mp mem with eq|rest
      · unfold entry at eq; cases eq; exact fresh
      have un := unused j b rest
      have bo : b ≠ o := by rintro rfl; rw [Heap.get_set] at un; contradiction
      have ba : b ≠ a := by rintro rfl; rw [still] at un; contradiction
      rw [Heap.get_other _ _ _ _ bo,others b ba] at un
      exact un

end Ecma262.CollectionCost.Grouping
