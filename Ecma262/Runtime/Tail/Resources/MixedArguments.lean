module

public import Ecma262.Runtime.Tail.Resources.LexicalHistory
public import Ecma262.Runtime.StrictMode.Execution
public import Ecma262.Runtime.ArrowAudit.Closure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Mixed
open TemplateAudit (Exact)
open AnnexC (unmappedCell calleeDescriptor)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {h f : Heap} {r initial : Realm} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {c : Cell} {o : ObjectId}
local notation "machine" => ecmaDispatch initial opts host policy

def put (c : Cell) (k : Key) (p : Property) := {c with base := c.base.put k p}

private theorem define (found : h.objects o = some c) (plain : c.flavor = .ordinary)
    (simple : c.typedArray = none)
    (changed : c.base.defineOwnProperty k desc = (true,c.base.put k prop)) :
    Exact machine h (definePropertyOrThrow o k desc) (h.set o (put c k prop)) () := by
  apply Exact.define
  intro last out
  have selected : (machine).body h.contexts o c (.defineOwn k desc) =
      some (saveChange o c (c.base.defineOwnProperty k desc)) := by
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,plain,simple,ordinaryBody]
  rw [StringInstances.invoke_iff found selected,ArrayInstances.save_iff found,changed]
  exact Iff.rfl

def length (r : Realm) := put (unmappedCell r) lengthKey
  ⟨.data (.number (.ofInt 0)) true,false,true⟩
def iter (r : Realm) := put (length r) (.sym r.iteratorSymbol)
  ⟨.data (.object r.arrayValues) true,false,true⟩
def arguments (r : Realm) := put (iter r) (key "callee")
  ⟨.accessor (some r.throwTypeError) (some r.throwTypeError),false,false⟩

/-- Keep all writes, not just the final shape, including effects on
enumeration records. Empty actual arguments still create an unmapped
object with length, @@iterator, and a poisoned callee accessor. -/
def withArgs (h : Heap) (r : Realm) (o : ObjectId) :=
  (((h.set o (unmappedCell r)).set o (length r)).set o (iter r)).set o (arguments r)

theorem unmapped {out : Outcome ObjectId} :
    Runs machine h (createUnmappedArgumentsObject r []) f out ↔
      ∃ o, h.objects o = none ∧ f = withArgs h r o ∧ out = .ok o := by
  unfold createUnmappedArgumentsObject
  rw [show (@Bind.bind Program _ ObjectId ObjectId) = Program.bind from rfl,Conventions.steps_iff]
  have more (o : ObjectId) :
      Exact machine (h.set o (unmappedCell r)) (do
        argumentsLength o []
        indexedArguments o []
        createNonEnumerableDataPropertyOrThrow o (.sym r.iteratorSymbol) (.object r.arrayValues)
        definePropertyOrThrow o (key "callee") (calleeDescriptor r)
        return o) (withArgs h r o) o := by
    have len : Exact machine (h.set o (unmappedCell r)) (argumentsLength o [])
        ((h.set o (unmappedCell r)).set o (length r)) () :=
      define (Heap.get_set ..) rfl rfl (k := lengthKey)
        (desc := dataDescriptor (.number (.ofInt 0)) false)
        (prop := ⟨.data (.number (.ofInt 0)) true,false,true⟩) rfl
    have iterator : Exact machine ((h.set o (unmappedCell r)).set o (length r))
        (createNonEnumerableDataPropertyOrThrow o (.sym r.iteratorSymbol) (.object r.arrayValues))
        (((h.set o (unmappedCell r)).set o (length r)).set o (iter r)) () :=
      define (Heap.get_set ..) rfl rfl (k := .sym r.iteratorSymbol)
        (desc := dataDescriptor (.object r.arrayValues) false)
        (prop := ⟨.data (.object r.arrayValues) true,false,true⟩) rfl
    have poison : Exact machine (((h.set o (unmappedCell r)).set o (length r)).set o (iter r))
        (definePropertyOrThrow o (key "callee") (calleeDescriptor r)) (withArgs h r o) () :=
      define (Heap.get_set ..) rfl rfl (k := key "callee") (desc := calleeDescriptor r)
        (prop := ⟨.accessor (some r.throwTypeError) (some r.throwTypeError),false,false⟩) rfl
    apply Exact.bind len
    apply Exact.bind (Exact.done _ _ ())
    apply Exact.bind iterator
    exact Exact.bind poison (.done _ _ _)
  constructor
  · rintro ⟨_,_,created,rest⟩
    obtain ⟨o,fresh,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp created
    exact ⟨o,fresh,(more o _ _).mp rest⟩
  · rintro ⟨o,fresh,rfl,rfl⟩
    exact ⟨_,_,ArrayInstances.alloc_iff.mpr ⟨_,fresh,rfl,rfl⟩,(more o).run⟩

end Ecma262.Runtime.Tail.Resources.Mixed
