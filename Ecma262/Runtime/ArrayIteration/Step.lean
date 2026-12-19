module

public import Ecma262.Runtime.ArrayIteration.Measure

@[expose] public section

namespace Ecma262.Runtime.ArrayIteration
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (Entry enter wrap)
open StandardConstructors.Generic (iterCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o g fn id pairId err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value : Value} {kind : IterKind}
  {c source latest : Cell} {i len n : Nat} {it live : ArrayIterator}
local notation "dispatch" => ecmaDispatch initial opts host policy

open OperatorsAudit (followed_assoc)
open Enumeration (publish hasDone)
open ContainerIterators.Array (advance close rest)

def modify (g : ObjectId) (change : ArrayIterator → ArrayIterator) :=
  followed (objectSlot g) fun latest =>
    match latest.arrayIterator with
    | none => unavailable
    | some live => writeSlot g { latest with arrayIterator := some (change live) }

theorem run_modify (g : ObjectId) (change : ArrayIterator → ArrayIterator) :
    run δ (updateArrayIterator g change) = modify g change := by
  simp only [updateArrayIterator,modify,Bind.bind,run_bind,run_read]
  congr 1
  funext c
  cases c.arrayIterator
  · exact run_missing
  · exact run_write ..

theorem modify_iff (change : ArrayIterator → ArrayIterator) :
    modify g change h final out ↔ ∃ c it, h.objects g = some c ∧ c.arrayIterator = some it ∧
      final = h.set g {c with arrayIterator := some (change it)} ∧ out = .ok () := by
  constructor
  · rintro (⟨_,_,⟨c,found,rfl,eq⟩,wrote⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · cases eq
      rename_i z cell
      cases slot : cell.arrayIterator <;> rw [slot] at wrote
      · contradiction
      · exact ⟨_,_,found,by assumption,wrote.2⟩
    · contradiction
  · rintro ⟨c,it,found,slot,rfl,rfl⟩
    refine .inl ⟨h,c,⟨_,found,rfl,rfl⟩,?_⟩
    simp only [slot]
    exact ⟨⟨_,found⟩,rfl,rfl⟩

/-- Save the original index and kind across evaluation of length but
write only the designated field of the then-current iterator. -/
def resume (δ : Dispatch) (r : Realm) (g o : ObjectId) (i : Nat) (kind : IterKind) (n : Nat) :=
  if i ≥ n then
    followed (modify g (fun it => {it with target := none})) fun _ =>
      presentation r .undefined true
  else
    followed (modify g (fun it => {it with index := i+1})) fun _ =>
      followed (projected δ r o i kind) fun v => presentation r v false

def active (δ : Dispatch) (r : Realm) (g : ObjectId) (it : ArrayIterator) :=
  match it.target with
  | none => presentation r .undefined true
  | some o =>
    followed (objectSlot o) fun obj =>
      followed (sample δ r o obj) (resume δ r g o it.index it.kind)

def next (δ : Dispatch) (r : Realm) : Value → Effect Value
  | .object g =>
    followed (objectSlot g) fun c =>
      match c.arrayIterator with
      | none => failure .typeError
      | some it => active δ r g it
  | _ => failure .typeError

theorem run_resume :
    run dispatch (rest r g o i kind n) = resume dispatch r g o i kind n := by
  unfold rest resume
  split
  · simp only [Bind.bind,run_bind,run_modify]
    congr 1
    funext u
    exact presentation_iff ..
  · simp only [Bind.bind,pure,run_bind,run_modify,projection]
    congr 1
    funext u
    congr 1
    funext v
    rw [← run_bind]
    exact presentation_iff ..

theorem run_next : run dispatch (arrayIteratorNext r recv) = next dispatch r recv := by
  cases recv <;> try exact run_raise _
  rename_i g
  simp only [arrayIteratorNext,requireObject,next,Bind.bind,run_bind,run_done,run_read,followed_success]
  apply congrArg (followed _)
  funext c
  cases c.arrayIterator with
  | none => exact run_raise _
  | some it =>
    simp only [active]
    cases it.target with
    | none => exact presentation_iff ..
    | some o =>
      simp only [run_bind,run_read]
      apply congrArg (followed _)
      funext src
      rw [← measured]
      have lemma_ (n : Nat) := run_resume (initial := initial) (opts := opts) (host := host)
        (policy := policy) (r := r) (g := g) (o := o) (i := it.index) (kind := it.kind) (n := n)
      have eq : resume dispatch r g o it.index it.kind =
          fun n => run dispatch (rest r g o it.index it.kind n) := funext fun n => (lemma_ n).symm
      rw [eq,← run_bind]
      unfold rest
      cases it.kind <;> cases eq : src.typedArray.isSome <;>
        simp only [ContainerIterators.Array.measure,eq,ite_true,ite_false,Bool.false_eq_true,
          ContainerIterators.Array.project,ContainerIterators.Array.endResult,Bind.bind,
          Program.bind_assoc] <;> rfl

end Ecma262.Runtime.ArrayIteration
