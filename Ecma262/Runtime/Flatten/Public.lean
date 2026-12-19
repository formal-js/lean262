module

public import Ecma262.Runtime.ArrayPublic.Species
public import Ecma262.Runtime.OperatorsAudit.Binary
public import Ecma262.Runtime.Flatten.Walk
public import Ecma262.Runtime.ArrayPublic.Receiver

@[expose] public section

namespace Ecma262.Runtime.Flatten
open ArrayFn ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def label (mapped : Bool) := if mapped then lit "flatMap" else lit "flat"
def op (mapped : Bool) := if mapped then ArrayMethod.flatMap else .flat

theorem Installed.functions (ins : Installed r h) (mapped : Bool) :
    ∃ fn, Link r h (label mapped) mapped.toNat (.array (op mapped)) fn := by
  apply ins.methods
  let row := (label mapped,mapped.toNat,op mapped)
  have member : row ∈ arrayMethods := by unfold row; cases mapped <;> decide +kernel
  simp only [StandardConstructors.Generic.catalog,List.mem_append] <;>
    left <;> apply List.mem_map.mpr <;>
    exact ⟨row,member,rfl⟩

def setup (δ : Dispatch) (r : Realm) (mapped : Bool) (arg : Value) : Effect Depth :=
  if mapped then followed (run δ (checkCallback arg)) fun _ => success (.finite 1)
  else if arg = .undefined then success (.finite 1)
  else followed (run δ (interpret (toIntegerOrInfinity r.options arg))) fun x =>
    success (Depth.ofExtended x)

def effect (δ : Dispatch) (r : Realm) (mapped : Bool) (recv : Value) (args : List Value) :
    Effect Value :=
  let arg := argument args 0
  let mapper := if mapped then some (arg,argument args 1) else none
  followed (ArrayPublic.receiver δ r recv) fun (o,len) =>
  followed (setup δ r mapped arg) fun depth =>
  followed (ArrayPublic.species δ r o 0) fun target =>
  followed (fun h => Walk δ r target h {source := o,len,depth,mapper} 0) fun _ =>
    success (.object target)

variable {δ : Dispatch} {r initial : Realm} {t : ObjectId} {h final : Heap}
  {mapped : Bool} {fn : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv : Value} {args : List Value}

theorem run_flatten (o : ObjectId) (len n : Nat) (depth : Depth) (mapper : Option (Value × Value)) :
    run δ (flattenIntoArray r t o len n depth mapper) =
      fun h => Walk δ r t h {source := o,len,depth,mapper} n := by
  funext x y out
  exact propext flatten_iff

theorem algorithm :
    run δ (builtinCall r fn (.array (op mapped)) recv args opts) = effect δ r mapped recv args := by
  cases mapped
  · change run δ (flat r recv (argument args 0)) = _
    simp only [flat,ArrayPublic.run_receiver,effect,setup,Bind.bind,pure,run_bind,Bool.false_eq_true,ite_false]
    congr 1
    funext x
    obtain ⟨o,len⟩ := x
    split <;> simp only [ArrayPublic.run_species,run_bind,run_done,run_flatten,OperatorsAudit.followed_assoc,followed_success]
  · change run δ (flatMap r recv (argument args 0) (argument args 1)) = _
    simp only [flatMap,ArrayPublic.run_species,ArrayPublic.run_receiver,effect,setup,Bind.bind,pure,run_bind,run_done,ite_true,run_flatten]
    congr 1
    funext x
    obtain ⟨o,len⟩ := x
    simp only [OperatorsAudit.followed_assoc,followed_success]

/-- Fetch either method from the initialized prototype and call it on
an arbitrary receiver. The recursive effect includes failed conversions,
species constructors, mapper calls and writes, preserving prior effects. -/
theorem Installed.observed_iff (installed : Installed r h)
    (link : Link r h (label mapped) mapped.toNat (.array (op mapped)) fn) :
    Runs (ecmaDispatch initial opts host policy) h (publicCall r (label mapped) recv args) final out ↔
    ArrayPublic.observe r fn (effect (ecmaDispatch initial opts host policy) r mapped recv args)
      h final out :=
  ArrayPublic.observed installed link algorithm

end Ecma262.Runtime.Flatten
