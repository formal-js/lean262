module

public import Ecma262.Runtime.ArrayEnds.Actions

@[expose] public section

namespace Ecma262.Runtime.ArrayEnds
open ReferenceRecords ArrayMoves
open OperatorsAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def resize (δ : Dispatch) (o : ObjectId) (n : Nat) : Effect Unit :=
  put δ o lengthKey (ArrayFn.number n)

def writeAt (δ : Dispatch) (o : ObjectId) (n : Nat) (v : Value) : Effect Unit :=
  followed (render n) fun key => put δ o key v

def items (δ : Dispatch) (o : ObjectId) : Nat → List Value → List (Effect Unit)
  | _,[] => []
  | i,v::vs => writeAt δ o i v :: items δ o (i+1) vs

variable {δ : Dispatch} {o : ObjectId} {r : Realm} {recv : Value}
    {vs : List Value} {i j n : Nat}

theorem zip (δ : Dispatch) (o : ObjectId) (i j : Nat) (vs : List Value) :
    (vs.zipIdx j).map (fun (v,k) => writeAt δ o (i+k) v) = items δ o (i+j) vs := by
  induction vs generalizing j with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.zipIdx_cons,List.map_cons,items,ih,Nat.add_assoc]

theorem writeItems (p : Program α) :
    run δ (Program.bind (ArrayFn.writeItems o i vs) (fun _ => p)) =
      actions (items δ o i vs) (run δ p) := by
  simp only [ArrayFn.writeItems,Bind.bind,Program.bind_assoc]
  have align := zip δ o i 0 vs
  rw [Nat.add_zero] at align
  rw [← align]
  apply run_actions
  rintro ⟨v,k⟩
  simp only [yielding,pure,run_bind,run_index,set_eq,writeAt,followed_assoc,run_done]

def empty (δ : Dispatch) (o : ObjectId) : Effect Value :=
  followed (resize δ o 0) fun _ => success .undefined

def pickLast (δ : Dispatch) (o : ObjectId) (n : Nat) : Effect Value :=
  followed (render (n-1)) fun last =>
    followed (method δ o (.get last (.object o))) fun value =>
      actions [ArrayMoves.update δ o (.delete last),resize δ o (n-1)] (success value)

def pop (δ : Dispatch) (r : Realm) (recv : Value) :=
  followed (ArrayPublic.receiver δ r recv) fun (o,n) =>
    if n = 0 then empty δ o else pickLast δ o n

theorem run_pop : run δ (ArrayFn.pop r recv) = pop δ r recv := by
  simp only [ArrayFn.pop,pop,Bind.bind,run_bind,ArrayPublic.run_receiver]
  congr 1; funext pair; obtain ⟨o,n⟩ := pair
  split <;> simp only [pickLast,empty,Runtime.get,ArrayFn.setLength,resize,run_index,
    set_eq,run_bind,pure,run_done,run_invoke,actions,deletePropertyOrThrow,check_eq]

def push (δ : Dispatch) (r : Realm) (recv : Value) (vs : List Value) :=
  followed (ArrayPublic.receiver δ r recv) fun (o,n) =>
    let m := n + vs.length
    if m > 2^53-1 then failure .typeError else
      actions (items δ o n vs ++ [resize δ o m]) (success (ArrayFn.number m))

theorem run_push : run δ (ArrayFn.push r recv vs) = push δ r recv vs := by
  simp only [ArrayFn.push,push,Bind.bind,run_bind,ArrayPublic.run_receiver]
  congr 1; funext pair; obtain ⟨o,n⟩ := pair
  split
  · exact run_raise _
  rw [writeItems,append]
  simp only [actions,ArrayFn.setLength,resize,run_bind,set_eq,pure,run_done]

def slideLeft (δ : Dispatch) (o : ObjectId) (n : Nat) :=
  (List.range' 1 (n-1)).map fun k => move δ o k (k-1)

def erase (δ : Dispatch) (o : ObjectId) (i : Nat) : Effect Unit :=
  followed (render i) fun k => ArrayMoves.update δ o (.delete k)

def shift (δ : Dispatch) (r : Realm) (recv : Value) :=
  followed (ArrayPublic.receiver δ r recv) fun (o,n) =>
    if n = 0 then empty δ o else
      followed (method δ o (.get (key "0") (.object o))) fun first =>
        actions (slideLeft δ o n ++ [erase δ o (n-1),resize δ o (n-1)]) (success first)

theorem run_shift : run δ (ArrayFn.shift r recv) = shift δ r recv := by
  simp only [ArrayFn.shift,shift,Bind.bind,run_bind,ArrayPublic.run_receiver,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.add_sub_cancel,Nat.div_one]
  congr 1; funext pair; obtain ⟨o,n⟩ := pair
  split
  · simp only [empty,ArrayFn.setLength,resize,run_bind,set_eq,pure,run_done]
  rw [run_bind,Runtime.get,run_invoke]
  congr 1; funext first
  rw [append,slideLeft,run_actions (step := fun k => move δ o k (k-1))]
  · simp only [erase,actions,ArrayFn.setLength,resize,run_bind,run_index,set_eq,deletePropertyOrThrow,
      check_eq,pure,run_done,followed_assoc]
  · intro k
    simp only [yielding,run_bind,pure,run_done,move_eq]

def slideRight (δ : Dispatch) (o : ObjectId) (n count : Nat) :=
  (List.range' 0 n).map fun i => move δ o (n-i-1) (n-i-1+count)

def unshift (δ : Dispatch) (r : Realm) (recv : Value) (vs : List Value) :=
  followed (ArrayPublic.receiver δ r recv) fun (o,n) =>
    let m := n + vs.length
    let done := actions [resize δ o m] (success (ArrayFn.number m))
    if vs.length > 0 then
      if m > 2^53-1 then failure .typeError else
        actions (slideRight δ o n vs.length ++ items δ o 0 vs) done
    else done

theorem run_unshift : run δ (ArrayFn.unshift r recv vs) = unshift δ r recv vs := by
  simp only [ArrayFn.unshift,unshift,Bind.bind,run_bind,ArrayPublic.run_receiver,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,
    Nat.add_sub_cancel,Nat.div_one]
  congr 1; funext pair; obtain ⟨o,n⟩ := pair
  split
  · split
    · exact run_raise _
    rw [append,slideRight,run_actions (step := fun i => move δ o (n-i-1) (n-i-1+vs.length))]
    · rw [writeItems]
      simp only [actions,ArrayFn.setLength,resize,run_bind,set_eq,pure,run_done]
    · intro k
      simp only [yielding,run_bind,pure,run_done,move_eq]
  · simp only [actions,ArrayFn.setLength,resize,run_bind,set_eq,pure,run_done]

end Ecma262.Runtime.ArrayEnds
