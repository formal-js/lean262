import Ecma262.Runtime.ArrayFrom

namespace Checks.ArrayFrom
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ArrayFrom
open StandardConstructors.Generic (sized)
open DestructuringAudit.Fresh (data)
open ReflectAudit (plain)
open ReflectAudit.Order (Pop mark)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r : Realm} {h : Heap} {o t err pop identity p q handler : ObjectId}

/-- An array-like hole becomes an own property, unlike Array.prototype.map.
The result agrees at every location with Array.of(undefined). -/
theorem hole (ins : Installed r h) (found : h.objects o = some (sized 1 false))
    (free : h.objects t = none) :
    let out := Holes.after r h t .undefined
    Runs (ecmaDispatch r) h (publicCall r (lit "from") .undefined [.object o]) out (.ok (.object t)) ∧
    Runs (ecmaDispatch r) h (publicCall r (lit "of") .undefined [.undefined]) out (.ok (.object t)) ∧
    StandardObjects.own out t lengthKey = some (ArrayInstances.lengthProp 1 true) ∧
    StandardObjects.own out t (key "0") = some (data .undefined) := by
  obtain ⟨a,b,_⟩ := Holes.public_call ins found free
  refine ⟨a,b,?_⟩
  simp only [StandardObjects.own,Holes.after,Heap.get_set,Option.bind_some]
  exact ⟨rfl,rfl⟩

/-- No assumptions on either input, even on the existence of referenced
objects, are needed to observe the invalid-mapper error. -/
theorem invalid (ins : Installed r h) (free : h.objects err = none) (ctor items : Value) :
    Runs (ecmaDispatch r) h (publicCall r (lit "from") ctor [items,.null])
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  (ins.rejected ctor items).mpr ⟨err,free,rfl,rfl⟩

/-- No traps on the handlers are invoked, even across two proxies. -/
theorem chain (ins : Installed r h) (outer : h.objects p = some c)
    (a : c.flavor = .proxy (some (q,handler))) (b : c.typedArray = none)
    (inner : h.objects q = some d) (g : d.flavor = .proxy (some (o,handler)))
    (k : d.typedArray = none) (found : h.objects o = some e)
    (arr : e.flavor = .array) (bare : e.typedArray = none) :
    Runs (ecmaDispatch r) h (publicCall r (lit "isArray") .null [.object p]) h (.ok (.boolean true)) :=
  (ins.classify (.proxy outer a b (.proxy inner g k (.array found arr bare)))).mpr ⟨rfl,rfl⟩

theorem revoked (ins : Installed r h) (outer : h.objects p = some c)
    (a : c.flavor = .proxy (some (q,handler))) (b : c.typedArray = none)
    (inner : h.objects q = some d) (g : d.flavor = .proxy none) (k : d.typedArray = none)
    (free : h.objects err = none) :
    Runs (ecmaDispatch r) h (publicCall r (lit "isArray") .null [.object p])
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) :=
  (ins.revoked (.proxy outer a b (.revoked inner g k))).mpr ⟨err,free,rfl,rfl⟩

/-- Same mapper and return function in both cases. If next succeeds,
the mapper throws and the return function installs a length property.
If next fails, no such property is installed. -/
theorem closing (ins : Installed r h) (ident : Closing.Identity r h identity) (entry : Pop r h pop)
    (works : Bool) (found : h.objects o = some (plain (Closing.self r identity pop works)))
    (room : h.objects t = none) (free : h.objects err = none) (diff : err ≠ t) :
    let last := Closing.endHeap r h t err o identity pop works
    Runs (ecmaDispatch r) h (publicCall r (lit "from") .undefined [.object o,.object pop])
      last (.error (.thrown (.object err))) ∧
    StandardObjects.own last o lengthKey =
      if works then some (data (.number .zero)) else none :=
  ⟨Closing.call ins ident entry found room free diff,Closing.marker found room free⟩

/-- At exactly the safe-integer bound, return is looked up and called,
even with an absent mapper. Its non-object result cannot replace the throw. -/
theorem capacity (entry : Pop r h pop)
    (found : h.objects o = some (plain (Closing.self r identity pop true)))
    (free : h.objects err = none) (target : ObjectId) :
    let failed := h.set err (errorCell (r.errorProto (.native .typeError)))
    let last := failed.set o (mark (Closing.self r identity pop true))
    turn (ecmaDispatch r) ⟨r,target,Closing.record o identity true,.undefined,.undefined⟩
      (2^53-1) h last (.error (.thrown (.object err))) := by
  have ne : o ≠ err := by rintro rfl; rw [found] at free; contradiction
  refine (overflow (Nat.le_refl _)).mpr ⟨err,.ok (some .undefined),free,?_,rfl⟩
  exact Closing.cleanup (WeakConstructors.Entry.after entry
      (Heap.get_other _ _ _ _ (WeakConstructors.Entry.fresh_ne entry free)))
    ((Heap.get_other _ _ _ _ ne).trans found)

end Checks.ArrayFrom
