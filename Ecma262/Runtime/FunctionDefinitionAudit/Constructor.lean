module

public import Ecma262.Runtime.FunctionDefinitionAudit.Create
public import Ecma262.Runtime.ReferenceRecords.Private

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h final : Heap} {out : Outcome Unit} {fn : ObjectId} {cell : Cell} {context : FunctionSlots}

def flagged (cell : Cell) : Cell := {cell with constructor := true, constructorKind := .base}

def emptyPrototype (r : Realm) := ordinaryWithSlots (some r.objectProto) []

def prototype (r : Realm) (fn : ObjectId) : Cell :=
  let p := emptyPrototype r
  {p with base := p.base.put (key "constructor") ⟨.data (.object fn) true,false,true⟩}

def constructorCell (cell : Cell) (proto : ObjectId) : Cell :=
  {flagged cell with base := cell.base.put (key "prototype") ⟨.data (.object proto) true,false,false⟩}

def constructed (h : Heap) (r : Realm) (fn : ObjectId) (cell : Cell) (proto : ObjectId) : Heap :=
  let marked := h.set fn (flagged cell)
  let linked := (marked.set proto (emptyPrototype r)).set proto (prototype r fn)
  linked.set fn (constructorCell cell proto)

private theorem define {δ : Dispatch} {old : Cell} {o : ObjectId} {key : Key} {desc : Descriptor}
    (live : h.objects o = some old)
    (response : δ.body h.contexts o old (.defineOwn key desc) = some (saveChange o old (true,next))) :
    Runs δ h (definePropertyOrThrow o key desc) final out ↔
      final = h.set o {old with base := next} ∧ out = .ok () := by
  constructor
  · intro run
    unfold definePropertyOrThrow checkSuccess at run
    obtain ⟨_,_,step,check⟩ := Conventions.steps_iff.mp run
    obtain ⟨_,_,found,dispatch,update⟩ := Conventions.method_iff.mp step
    rw [live] at found
    cases found
    rw [response] at dispatch
    cases dispatch
    obtain ⟨rfl,rfl⟩ := (ArrayInstances.save_iff live _).mp update
    cases check
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .step (.invoke live response ((ArrayInstances.save_iff live _).mpr ⟨rfl,rfl⟩)) .done

private def link (proto fn : ObjectId) :=
  definePropertyOrThrow proto (key "constructor")
    ⟨.data (some (.object fn)) (some true),some false,some true⟩

private theorem link_iff (live : h.objects proto = some (emptyPrototype r)) :
    Runs (ecmaDispatch initial opts host policy) h (link proto fn) final out ↔
      final = h.set proto (prototype r fn) ∧ out = .ok () :=
  define (next := (prototype r fn).base) live rfl

private def install (fn proto : ObjectId) :=
  definePropertyOrThrow fn (key "prototype")
    ⟨.data (some (.object proto)) (some true),some false,some false⟩

private theorem install_iff (live : h.objects fn = some (flagged cell))
    (kind : cell.flavor = .function context) (ext : cell.base.extensible = true)
    (unused : cell.base.own (key "prototype") = none) :
    Runs (ecmaDispatch initial opts host policy) h (install fn proto) final out ↔
      final = h.set fn (constructorCell cell proto) ∧ out = .ok () := by
  unfold install
  refine define (next := (constructorCell cell proto).base) live ?_
  simp only [ecmaDispatch,flagged,kind,functionBody,ordinaryBody,Ordinary.defineOwnProperty,
    Descriptor.validate,ext,unused]
  rfl

private def allocatePrototype (r : Realm) (fn : ObjectId) : Program ObjectId := do
  let p ← ordinaryObjectCreate (some r.objectProto)
  link p fn
  return p

private theorem allocate_iff (r : Realm) (fn : ObjectId) :
    Runs (ecmaDispatch initial opts host policy) h (allocatePrototype r fn) final answer ↔
      ∃ p, h.objects p = none ∧
        final = (h.set p (emptyPrototype r)).set p (prototype r fn) ∧ answer = .ok p := by
  unfold allocatePrototype
  constructor
  · intro run
    obtain ⟨_,_,alloc,tail⟩ := Conventions.steps_iff.mp run
    obtain ⟨p,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp alloc
    obtain ⟨_,_,back,ret⟩ := Conventions.steps_iff.mp tail
    obtain ⟨rfl,rfl⟩ := (link_iff (r := r) (Heap.get_set ..)).mp back
    cases ret
    exact ⟨p,free,rfl,rfl⟩
  · rintro ⟨p,free,rfl,rfl⟩
    refine .step (.alloc free) ?_
    exact .step (.invoke (Heap.get_set ..) rfl (.step (.write (Heap.get_set ..)) .done)) .done

private theorem preserved {r : Realm} (ne : fn ≠ p) :
    (((h.set fn (flagged cell)).set p (emptyPrototype r)).set p (prototype r fn)).objects fn =
      some (flagged cell) := by
  rw [Heap.get_other _ _ _ _ ne,Heap.get_other _ _ _ _ ne,Heap.get_set]

private theorem stages (r : Realm) (fn : ObjectId) :
    makeConstructor r fn = Program.bind (read fn) (fun c => Program.bind (write fn (flagged c))
      (fun _ => Program.bind (allocatePrototype r fn) (install fn))) := by
  simp only [allocatePrototype,Bind.bind,Program.bind_assoc]
  rfl

private theorem writeResult {δ : Dispatch} {answer : Outcome Unit}
    (run : Runs δ h (write fn cell) final answer) :
    final = h.set fn cell ∧ answer = .ok () := by
  have proof : ReferenceRecords.run δ (write fn cell) h final answer := run
  rw [ReferenceRecords.run_write] at proof
  exact proof.2

theorem constructor_iff (live : h.objects fn = some cell) (kind : cell.flavor = .function context)
    (ext : cell.base.extensible = true) (unused : cell.base.own (key "prototype") = none) (r : Realm) :
    Runs (ecmaDispatch initial opts host policy) h (makeConstructor r fn) final out ↔
      ∃ p, h.objects p = none ∧ fn ≠ p ∧ final = constructed h r fn cell p ∧ out = .ok () := by
  rw [stages]
  constructor
  · intro run
    obtain ⟨_,_,read,tail⟩ := Conventions.steps_iff.mp run
    obtain ⟨_,found,rfl,rfl⟩ := EnvironmentRecords.issued read
    rw [live] at found
    cases found
    obtain ⟨_,_,write,next⟩ := Conventions.steps_iff.mp tail
    obtain ⟨rfl,rfl⟩ := writeResult write
    obtain ⟨_,_,alloc,install⟩ := Conventions.steps_iff.mp next
    obtain ⟨p,free,rfl,rfl⟩ := (allocate_iff r fn).mp alloc
    have ne : fn ≠ p := by rintro rfl; rw [Heap.get_set] at free; contradiction
    rw [Heap.get_other _ _ _ _ (Ne.symm ne)] at free
    exact ⟨p,free,ne,(install_iff (preserved ne) kind ext unused).mp install⟩
  · rintro ⟨p,free,ne,rfl,rfl⟩
    refine .step (.read live) (.step (.write live) ?_)
    refine (Conventions.steps_iff (p := allocatePrototype r fn) (k := install fn)).mpr ⟨_,.ok p,(allocate_iff r fn).mpr ⟨p,?_,rfl,rfl⟩,?_⟩
    · rw [Heap.get_other _ _ _ _ (Ne.symm ne),free]
    · exact (install_iff (preserved ne) kind ext unused).mpr ⟨rfl,rfl⟩

theorem constructor_pair (ne : fn ≠ p) :
    (constructed h r fn cell p).objects fn = some (constructorCell cell p) ∧
    (constructed h r fn cell p).objects p = some (prototype r fn) ∧
    (constructorCell cell p).base.own (key "prototype") =
      some ⟨.data (.object p) true,false,false⟩ ∧
    (prototype r fn).base.own (key "constructor") =
      some ⟨.data (.object fn) true,false,true⟩ := by
  refine ⟨Heap.get_set ..,?_,rfl,rfl⟩
  unfold constructed
  rw [Heap.get_other _ _ _ _ (Ne.symm ne),Heap.get_set]

end Ecma262.Runtime.FunctionDefinitionAudit
