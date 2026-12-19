import Ecma262.Runtime.Object

namespace Checks.InternalSlots
open Ecma262 Ecma262.Runtime

theorem initialized (xs : List String) :
    (ordinarySkeleton xs).lookup "Extensible" = some (.extensible true) ∧
    (ordinarySkeleton xs).lookup "PrivateElements" = some (.privateElements []) ∧
    (ordinarySkeleton xs).lookup "Prototype" = some .undefined := by
  simp [ordinarySkeleton,makeBasicObject,BasicObject.lookup,guard]

def overrides : Overrides := ⟨true,true,true,true⟩

theorem proxy_skeleton :
    let p := makeBasicObject ["ProxyHandler","ProxyTarget"] overrides
      (by simp [Overrides.valid,overrides])
    p.lookup "Prototype" = none ∧ p.lookup "Extensible" = none ∧
    p.lookup "ProxyTarget" = some .undefined ∧ p.flavor = .ordinary := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem reserved_slot (proto : Option ObjectId) (slot : RequiredSlot) :
    (ordinaryWithSlots proto [slot.name]).hasInternalSlot slot = true := by
  cases slot <;> rfl

theorem empty_slot_present (δ : Dispatch) (h : Heap) (p : Option ObjectId) (slot : RequiredSlot)
    (fresh : h.objects o = none) :
    ∃ h', Runs δ h (ordinaryObjectCreateWithSlots p [slot.name]) h' (.ok o) ∧
      Runs δ h' (requireInternalSlot (.object o) slot) h' (.ok ()) := by
  refine ⟨_,ordinary_with_slots_allocates δ h p [slot.name] fresh,?_⟩
  apply require_present _ _ _ (reserved_slot p slot)
  simp [Heap.set]

theorem detached (base : Ordinary) :
    let c : Cell := {base, buffer := some { data := none }}
    c.hasInternalSlot .ArrayBufferData = true ∧
    c.hasInternalSlot .ArrayBufferMaxByteLength = false := ⟨rfl,rfl⟩

theorem cleared (base : Ordinary) :
    ({base, weakRefTarget := some none} : Cell).hasInternalSlot .WeakRefTarget = true := rfl

theorem no_proxy_forwarding (δ : Dispatch) (h : Heap) (base : Ordinary)
    (found : h.objects o = some {base, flavor := .proxy pair}) :
    Runs δ h (requireInternalSlot (.object o) .MapData) h (.error (.fault .typeError)) :=
  require_absent δ h found rfl

end Checks.InternalSlots
