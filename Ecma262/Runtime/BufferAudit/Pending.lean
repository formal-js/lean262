module

public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.BufferAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Read the size slots during the private interval between creation and
attachment. In this interval, every assigned size is zero. -/
def priorSize (c : Cell) (name : String) : Option Nat :=
  if c.undefinedSlots.contains name then none else some 0

theorem skeleton (p : ObjectId) :
    let c := typedArrayCreate p
    c.base.prototype = some p ∧ c.base.extensible = true ∧ c.privateElements = [] ∧
    c.flavor = .unbackedTypedArray ∧ c.hasViewedBuffer = true ∧
    c.hasInternalSlot .TypedArrayName = true ∧ c.pendingTyped = none ∧
    c.typedArray = none ∧ c.undefinedSlots =
      ["ViewedArrayBuffer","TypedArrayName","ContentType","ByteLength","ByteOffset","ArrayLength"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem named (p : ObjectId) (e : Buffer.Element) (absent : Bool) :
    let c := pendingView p e absent
    c.base.prototype = some p ∧ c.flavor = .unbackedTypedArray ∧ c.hasViewedBuffer = true ∧
    c.hasInternalSlot .TypedArrayName = true ∧ c.pendingTyped = some e ∧
    c.typedArray = none ∧ "ViewedArrayBuffer" ∈ c.undefinedSlots ∧
    ∀ s ∈ typedSizeNames, priorSize c s = if absent then some 0 else none := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,List.mem_cons_self,?_⟩
  intro s hs
  simp only [typedSizeNames,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl <;> cases absent <;> rfl

theorem attached (p : ObjectId) (e : Buffer.Element) (absent : Bool) (v : TypedArraySlots) :
    (pendingView p e absent).attachView v =
      {base := Ordinary.create (some p),typedArray := some v} := by
  cases absent <;> rfl

theorem routing (initial : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (stack : ContextStack) (o p : ObjectId) (e : Buffer.Element)
    (absent : Bool) (v : TypedArraySlots) (m : Method α) :
    let δ := ecmaDispatch initial opts host policy
    let r := (stack.head?.map ExecutionContext.realm).getD initial
    let a := typedArrayCreate p
    let b := pendingView p e absent
    let c := b.attachView v
    δ.body stack o a m = typedArrayBody r o a m ∧
    δ.body stack o b m = typedArrayBody r o b m ∧
    δ.body stack o c m = typedArrayBody r o c m :=
  ⟨rfl,rfl,rfl⟩

end Ecma262.Runtime.BufferAudit
