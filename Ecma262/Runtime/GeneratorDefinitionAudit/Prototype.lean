module

public import Ecma262.Runtime.FunctionDefinitionAudit.Create
public import Ecma262.Runtime.ArrowAudit.Name
public import Ecma262.Runtime.GeneratorCreate

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorDefinitionAudit
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h final : Heap} {r : Realm} {fn : ObjectId} {cell : Cell} {slots : FunctionSlots}
    {out : Outcome Unit}

def prototype (r : Realm) (async : Bool) : Cell :=
  {base := Ordinary.create (some (r.generatorProto async))}

def property (proto : ObjectId) : Property := ⟨.data (.object proto) true,false,false⟩
def descriptor (proto : ObjectId) : Descriptor :=
  ⟨.data (some (.object proto)) (some true),some false,some false⟩

def install (c : Cell) (proto : ObjectId) : Cell :=
  {c with base := c.base.put (key "prototype") (property proto)}

private theorem define_iff (live : h.objects fn = some cell) (function : cell.flavor = .function slots)
    (ext : cell.base.extensible = true) (fresh : cell.base.own (key "prototype") = none)
    (proto : ObjectId) :
    Runs (ecmaDispatch initial opts host policy) h
      (definePropertyOrThrow fn (key "prototype") (descriptor proto)) final out ↔
      final = h.set fn (install cell proto) ∧ out = .ok () := by
  have method : (ecmaDispatch initial opts host policy).body h.contexts fn cell
      (.defineOwn (key "prototype") (descriptor proto)) =
        some (saveChange fn cell (true,(install cell proto).base)) := by
    simp only [ecmaDispatch,function,functionBody,ordinaryBody,Ordinary.defineOwnProperty,
      Descriptor.validate,ext,fresh]
    rfl
  constructor
  · intro run
    unfold definePropertyOrThrow checkSuccess at run
    obtain ⟨_,_,changed,check⟩ := Conventions.steps_iff.mp run
    obtain ⟨_,_,present,dispatch,update⟩ := Conventions.method_iff.mp changed
    rw [live] at present
    cases present
    rw [method] at dispatch
    cases dispatch
    obtain ⟨rfl,rfl⟩ := (ArrayInstances.save_iff live _).mp update
    cases check
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .step (.invoke live method ((ArrayInstances.save_iff live _).mpr ⟨rfl,rfl⟩)) .done

def attach (h : Heap) (fn : ObjectId) (c : Cell) (r : Realm) (async : Bool) (proto : ObjectId) : Heap :=
  (h.set proto (prototype r async)).set fn (install c proto)

/-- The operation always uses a fresh ordinary object. The complete
post-heap records both allocation and the function property write. -/
theorem prototype_iff (live : h.objects fn = some cell) (function : cell.flavor = .function slots)
    (ext : cell.base.extensible = true) (free : cell.base.own (key "prototype") = none)
    (r : Realm) (async : Bool) :
    Runs (ecmaDispatch initial opts host policy) h (setGeneratorPrototype r fn async) final out ↔
      ∃ proto, h.objects proto = none ∧ final = attach h fn cell r async proto ∧ out = .ok () := by
  have still (proto : ObjectId) (fresh : h.objects proto = none) :
      (h.set proto (prototype r async)).objects fn = some cell := by
    have ne : fn ≠ proto := fun e => by subst proto; rw [fresh] at live;contradiction
    rw [Heap.get_other _ _ _ _ ne,live]
  unfold setGeneratorPrototype
  constructor
  · intro proof
    obtain ⟨_,_,allocation,assign⟩ := Conventions.steps_iff.mp proof
    obtain ⟨proto,fresh,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp allocation
    exact ⟨proto,fresh,(define_iff (still proto fresh) function ext free proto).mp assign⟩
  · rintro ⟨proto,fresh,rfl,rfl⟩
    exact Conventions.steps_iff.mpr ⟨_,_,ArrayInstances.alloc_iff.mpr ⟨proto,fresh,rfl,rfl⟩,
      (define_iff (still proto fresh) function ext free proto).mpr ⟨rfl,rfl⟩⟩

theorem prototype_shape (r : Realm) (async : Bool) :
    (prototype r async).base.prototype = some (r.generatorProto async) ∧
    (prototype r async).base.extensible = true ∧
    (prototype r async).flavor = .ordinary ∧
    (∀ k, (prototype r async).base.own k = none) ∧
    (prototype r async).base.own (key "constructor") = none :=
  ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

theorem attach_shape (live : h.objects fn = some cell) (fresh : h.objects proto = none)
    (r : Realm) (async : Bool) :
    let final := attach h fn cell r async proto
    fn ≠ proto ∧ final.objects fn = some (install cell proto) ∧
    final.objects proto = some (prototype r async) ∧
    (install cell proto).base.own (key "prototype") = some (property proto) := by
  have ne : fn ≠ proto := fun e => by subst proto; rw [fresh] at live;contradiction
  exact ⟨ne,Heap.get_set ..,by rw [attach,Heap.get_other _ _ _ _ (Ne.symm ne),Heap.get_set],
    by simp [install,Ordinary.put]⟩

end Ecma262.Runtime.GeneratorDefinitionAudit
