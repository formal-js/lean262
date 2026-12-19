module

public import Ecma262.CollectionCost.Counted
public import Ecma262.CollectionKeys.Direct

@[expose] public section

namespace Ecma262.CollectionCost.Counted
open Ecma262.Runtime Collections CollectionKeys CollectionKeys.Direct
set_option maxHeartbeats 1800000

abbrev Change (α : Type) := Value × Option (Counted α)

def expose (op : Change α) : Update α := (op.1,op.2.map (fun t => t.view))

def mapOp (s : Counted Value) (o : ObjectId) (k v : Value) : MapCall → Change Value
  | .clear => (.undefined,some s.clear)
  | .delete => let p := s.remove k; (.boolean p.1,some p.2)
  | .get => (s.get k,none)
  | .getOrInsert => let p := s.reserve k v; (p.1,some p.2)
  | .has => (.boolean (s.has k),none)
  | .set => (.object o,some (s.put k v))
  | .size => (.number (Number.ofInt s.live),none)

def setOp (s : Counted Unit) (o : ObjectId) (k : Value) : SetCall → Change Unit
  | .clear => (.undefined,some s.clear)
  | .delete => let p := s.remove k; (.boolean p.1,some p.2)
  | .has => (.boolean (s.has k),none)
  | .add => (.object o,some (s.put k ()))
  | .size => (.number (Number.ofInt s.live),none)

theorem remove_view (s : Counted α) (k : Value) :
    (s.remove k).1 = Collections.has s.view k ∧
    (s.remove k).2.view = (Collections.delete k s.view).2 :=
  ⟨(congrArg Prod.fst (s.toStore.remove_eq k)).trans (delete_result _ _).1,
    congrArg Prod.snd (s.toStore.remove_eq k)⟩

theorem map_effect (s : Counted Value) (o : ObjectId) (k v : Value) (op : MapCall) :
    expose (s.mapOp o k v op) = op.effect o s.view k v := by
  cases op <;> simp [expose,mapOp,MapCall.effect,clear,Store.eraseAll_eq,Store.get_eq,
    Store.has_eq,(s.remove_view k).1,(s.remove_view k).2,put,Store.put_eq,
    sizeValue,s.count,reserve,← s.toStore.reserve_eq k v]

theorem set_effect (s : Counted Unit) (o : ObjectId) (k : Value) (op : SetCall) :
    expose (s.setOp o k op) = op.effect o s.view k := by
  cases op <;> simp [expose,setOp,SetCall.effect,clear,Store.eraseAll_eq,
    Store.has_eq,(s.remove_view k).1,(s.remove_view k).2,put,Store.add_eq,
    sizeValue,s.count]

variable {δ : Dispatch} {h f : Heap} {o : ObjectId} {c : Cell}
    {out : Outcome Value} {r : Realm}

theorem map_run {s : Counted Value} (found : h.objects o = some c)
    (slot : c.mapData = some s.view) (op : MapCall) (args : List Value) :
    let change := expose (s.mapOp o (argument args 0) (argument args 1) op)
    Runs δ h (ClosureIterators.mapMethod r op.method (.object o) args) f out ↔
      f = install h o (fun data => {c with mapStorage := some (.load data)}) change.2 ∧
        out = .ok change.1 := by
  dsimp only
  rw [map_effect]
  exact Direct.map_iff found slot op args

theorem set_run {s : Counted Unit} (found : h.objects o = some c)
    (slot : c.setData = some s.view) (op : SetCall) (args : List Value) :
    let change := expose (s.setOp o (argument args 0) op)
    Runs δ h (ClosureIterators.setMethod r op.method (.object o) args) f out ↔
      f = install h o (fun data => {c with setStorage := some (.load data)}) change.2 ∧
        out = .ok change.1 := by
  dsimp only
  rw [set_effect]
  exact Direct.set_iff found slot op args

end Ecma262.CollectionCost.Counted
