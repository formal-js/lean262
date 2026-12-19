module

public import Ecma262.CollectionCost.Methods

@[expose] public section

namespace Ecma262.CollectionCost.Store
open Ecma262.Runtime Collections CollectionKeys CollectionKeys.Methods
set_option maxHeartbeats 1800000

def updated (s : Store α) (k : Value) : Reply α → Option (Store α)
  | .done _ => none
  | .remove => some (s.remove k).2
  | .store v _ => some (s.put k v)

def weakSetOp (s : Store Unit) (o : ObjectId) (allowed : Bool) (k : Value)
    (op : WeakSetMethod) : Outcome Value × Option (Store Unit) :=
  let reply := setReply op (.object o) allowed (s.has k)
  (reply.outcome,s.updated k reply)

/-- A missing reply means that callability has to be checked, even
when a key is present. Its separate computation may re-enter user code. -/
def weakMapOp (s : Store Value) (o : ObjectId) (allowed : Bool) (k v : Value)
    (op : WeakMapMethod) : Option (Outcome Value × Option (Store Value)) := do
  let reply ← mapReply op (.object o) v allowed (s.read k)
  return (reply.outcome,s.updated k reply)

theorem update_eq (s : Store α) (k : Value) (reply : Reply α)
    (cell : Entries α → Cell) (h : Heap) (o : ObjectId) :
    Direct.install h o cell ((s.updated k reply).map view) = reply.finish cell h o s.view k := by
  cases reply <;> simp [updated,Direct.install,Reply.finish,Reply.entries,put_eq,← remove_eq]

variable {δ : Dispatch} {h f : Heap} {o : ObjectId} {c : Cell} {out : Outcome Value}

theorem weak_set {s : Store Unit} (found : h.objects o = some c)
    (slot : c.weakSetData = some s.view) (op : WeakSetMethod) (args : List Value) :
    let key := argument args 0
    let a := s.weakSetOp o (Identity.language h key) key op
    Runs δ h (weakSetMethod op (.object o) args) f out ↔
      f = Direct.install h o (setCell c) (a.2.map view) ∧ out = a.1 := by
  simp only [weakSetOp,has_eq,update_eq]
  exact Methods.set_iff found slot op args

theorem weak_map {s : Store Value} (found : h.objects o = some c)
    (slot : c.weakMapData = some s.view) (op : WeakMapMethod) (args : List Value)
    {a : Outcome Value × Option (Store Value)}
    (answered : s.weakMapOp o (Identity.language h (argument args 0))
      (argument args 0) (argument args 1) op = some a) :
    Runs δ h (weakMapMethod op (.object o) args) f out ↔
      f = Direct.install h o (mapCell c) (a.2.map view) ∧ out = a.1 := by
  simp only [weakMapOp,read_eq] at answered
  cases eq : mapReply op (.object o) (argument args 1) (Identity.language h (argument args 0))
      (lookup (argument args 0) s.view) with
  | none => rw [eq] at answered; cases answered
  | some reply =>
    rw [eq] at answered
    cases answered
    rw [update_eq]
    exact Methods.map_iff found slot op args eq

theorem needs_callback_check (s : Store Value) (o : ObjectId) (allowed : Bool)
    (k v : Value) (op : WeakMapMethod) :
    s.weakMapOp o allowed k v op = none ↔
      allowed = true ∧ op = .getOrInsertComputed := by
  cases op <;> cases allowed <;> simp [weakMapOp,mapReply]

end Ecma262.CollectionCost.Store
