module

public import Ecma262.CollectionCost.OrderedReserve
public import Ecma262.CollectionCost.History

@[expose] public section

namespace Ecma262.CollectionCost.Ordered
open Ecma262.Runtime Collections CollectionKeys.Direct Counted

/-- Reuse the keyed collection history for arbitrary sequences of direct
calls. Auxiliary writes on each update maintain iteration order throughout. -/
def applyMap (o : ObjectId) (s : Ordered Value) (op : Request MapCall) :
    Value × Ordered Value :=
  let k := argument op.2 0
  let v := argument op.2 1
  match op.1 with
  | .clear => (.undefined,s.clear)
  | .delete => let p := s.remove k; (.boolean p.1,p.2)
  | .get => (s.get k,s)
  | .getOrInsert => s.reserve k v
  | .has => (.boolean (s.has k),s)
  | .set => (.object o,s.put k v)
  | .size => (.number (Number.ofInt s.live),s)

def applySet (o : ObjectId) (s : Ordered Unit) (op : Request SetCall) :
    Value × Ordered Unit :=
  let k := argument op.2 0
  match op.1 with
  | .clear => (.undefined,s.clear)
  | .delete => let p := s.remove k; (.boolean p.1,p.2)
  | .has => (.boolean (s.has k),s)
  | .add => (.object o,s.put k ())
  | .size => (.number (Number.ofInt s.live),s)

def project (p : β × Ordered α) : β × Counted α := (p.1,p.2.toCounted)

theorem project_map (o : ObjectId) (s : Ordered Value) (op : Request MapCall) :
    project (applyMap o s op) = Counted.applyMap o s.toCounted op := by
  rcases op with ⟨m,args⟩; cases m <;> rfl

theorem project_set (o : ObjectId) (s : Ordered Unit) (op : Request SetCall) :
    project (applySet o s op) = Counted.applySet o s.toCounted op := by
  rcases op with ⟨m,args⟩; cases m <;> rfl

theorem project_process (step : Ordered α → Op → Value × Ordered α)
    (base : Counted α → Op → Value × Counted α)
    (law : ∀ s op, project (step s op) = base s.toCounted op)
    (s : Ordered α) (ops : List Op) :
    project (process step s ops) = process base s.toCounted ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op later ih =>
    rw [process]
    conv => rhs; rw [process,← law]; simp only [project]
    rw [← ih (step s op).2]
    rfl

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {h f : Heap} {c : Cell}

theorem map_history {s : Ordered Value} (found : h.objects o = some c)
    (slot : c.mapData = some s.view) (ops : List (Request MapCall)) (answers : List Value) :
    History δ (mapBody r o) h ops f answers ↔
      f = mapFrame h o c (process (applyMap o) s ops).2.toCounted ∧
      answers = (process (applyMap o) s ops).1 := by
  rw [Counted.map_history (s := s.toCounted) found slot,
    ← project_process _ _ (project_map o) s ops]; rfl

theorem set_history {s : Ordered Unit} (found : h.objects o = some c)
    (slot : c.setData = some s.view) (ops : List (Request SetCall)) (answers : List Value) :
    History δ (setBody r o) h ops f answers ↔
      f = setFrame h o c (process (applySet o) s ops).2.toCounted ∧
      answers = (process (applySet o) s ops).1 := by
  rw [Counted.set_history (t := s.toCounted) found slot,
    ← project_process _ _ (project_set o) s ops]; rfl

end Ecma262.CollectionCost.Ordered
