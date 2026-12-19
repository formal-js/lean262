module

public import Ecma262.Runtime.BufferSlice.Copy
public import Ecma262.Runtime.BufferPublic

@[expose] public section

namespace Ecma262.Runtime.BufferSlice
open Memory ReferenceRecords
open BufferPublic (receiver run_receiver)
open ArrayMoves (clamped finishAt)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def slots (o : ObjectId) : Effect BufferSlots :=
  fun h z out => ∃ c b, h.objects o = some c ∧ c.buffer = some b ∧ z = h ∧ out = .ok b

def finish (δ : Dispatch) (target : ObjectId) (source : Option DataBlock)
    (first count : Nat) : Effect Value :=
  match source with
  | none => unavailable
  | some block => followed (run δ (copyIntoBuffer target block first count)) fun _ =>
      success (.object target)

/-- Local buffers re-read the source only after the result passes the
brand, detachment, identity, and minimum-length checks. -/
def ordinary (δ : Dispatch) (o target : ObjectId) (dst : BufferSlots)
    (first requested : Nat) : Effect Value :=
  if dst.detached || target == o || dst.byteLength < requested then failure .typeError
  else followed (slots o) fun current =>
    if current.detached then failure .typeError
    else if first < current.byteLength then
      finish δ target current.data first (min requested (current.byteLength-first))
    else success (.object target)

/-- In the shared case identity is that of the data block. Test it
before making the second sequentially consistent length observation. -/
def shared (δ : Dispatch) (target : ObjectId) (initial dst : BufferSlots)
    (first requested : Nat) : Effect Value :=
  if sameSharedBlock initial dst then failure .typeError
  else followed (run δ (arrayBufferByteLength target .sc)) fun current =>
    if current < requested then failure .typeError
    else finish δ target initial.data first requested

def after (δ : Dispatch) (isShared : Bool) (o target : ObjectId) (initial : BufferSlots)
    (first requested : Nat) : Effect Value :=
  followed (receiver (.object target) isShared) fun (_,dst) =>
    if isShared then shared δ target initial dst first requested
    else ordinary δ o target dst first requested

def create (δ : Dispatch) (r : Realm) (isShared : Bool) (o : ObjectId) (n : Nat) : Effect ObjectId :=
  followed (PromiseAudit.species δ r o (BufferConstructors.ctor isShared r)) fun ctor =>
    method δ ctor (.construct [.number (.ofInt n)] ctor)

def effect (δ : Dispatch) (r : Realm) (isShared : Bool) (recv start stop : Value) : Effect Value :=
  followed (receiver recv isShared) fun (o,initial) =>
  if initial.detached then failure .typeError else
  followed (if isShared then run δ (arrayBufferByteLength o .sc) else success initial.byteLength)
    fun len =>
  followed (clamped δ r start len) fun first =>
  followed (finishAt δ r stop len) fun last =>
  followed (create δ r isShared o (last-first)) fun target =>
    after δ isShared o target initial first (last-first)

variable {δ : Dispatch} {o target : ObjectId} {r : Realm}
  {isShared : Bool} {recv start stop : Value} {first count : Nat}

theorem slots_eq : run δ (bufferSlots o) = slots o := by
  funext h z out
  apply propext
  constructor
  · intro go
    cases go with
    | step read tail =>
      obtain ⟨c,live,rfl,rfl⟩ := Sharing.local_step read
      simp only [Program.bind] at tail
      cases slot : c.buffer with
      | none =>
        rw [slot] at tail
        exact (EnvironmentRecords.no_required tail).elim
      | some b =>
        rw [slot] at tail
        obtain ⟨_,eq,rfl,rfl⟩ := EnvironmentRecords.issued tail
        cases eq
        exact ⟨c,b,live,slot,rfl,rfl⟩
  · rintro ⟨c,b,live,slot,rfl,rfl⟩
    refine .step (.read live) ?_
    simp only [Program.bind,slot]
    exact .step .resolve .done

theorem finish_eq (source : Option DataBlock) :
    run δ (Program.bind (required source) fun block =>
       Program.bind (copyIntoBuffer target block first count) fun _ =>
         .done (.object target : Value)) = finish δ target source first count := by
  funext h z out
  cases source with
  | none =>
    simp only [run,EnvironmentRecords.required_iff,reduceCtorEq,false_and,exists_false,
      finish,unavailable]
  | some b =>
    simp only [run,EnvironmentRecords.required_iff,Option.some.injEq,exists_eq_left']
    rw [finish]
    change run δ (Program.bind _ _) _ _ _ = _
    simp only [run_bind,run_done]

theorem complete : run δ (sliceArrayBuffer r isShared recv start stop) =
    effect δ r isShared recv start stop := by
  have clamp (n : Nat) (x : Value) :
      run δ (interpret (toClampedIndex r.options x n)) = clamped δ r x n := ArrayMoves.run_clamped
  have put (data : Option DataBlock) (a : ObjectId) (i n : Nat) :
      followed (run δ (required data)) (fun block =>
        followed (run δ (copyIntoBuffer a block i n)) (fun _ => success (.object a))) =
        finish δ a data i n := by
    simpa only [run_bind,run_done] using
      finish_eq (δ := δ) (target := a) (first := i) (count := n) data
  cases isShared <;> by_cases last : stop = .undefined <;>
    simp only [sliceArrayBuffer,effect,after,ordinary,shared,create,BufferConstructors.ctor,
      Bind.bind,pure,run_bind,BufferPublic.run_receiver,run_if,run_raise,run_done,
      Bool.false_eq_true,ite_true,ite_false,clamp,finishAt,last,
      followed_success,PromiseAudit.run_species,construct,run_invoke,Option.getD_none,
      OperatorsAudit.followed_assoc,slots_eq,put]

end Ecma262.Runtime.BufferSlice
