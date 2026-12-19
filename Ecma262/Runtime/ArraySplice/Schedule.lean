module

public import Ecma262.Runtime.ArraySplice.Actions

@[expose] public section

namespace Ecma262.Runtime.ArraySplice
open ReferenceRecords OperatorsAudit ArrayMoves
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {δ : Dispatch} {o a : ObjectId} {start n del ins : Nat} {items : List Value}

def removed (o a : ObjectId) (start del : Nat) :=
  (List.range' 0 del).map fun i => Action.sparse o a (start+i) i

def slide (o : ObjectId) (n start del ins : Nat) : List Action :=
  if ins < del then
    ((List.range' start (n-del-start)).map fun k => Action.move o (k+del) (k+ins)) ++
    ((List.range' 0 (n-(n+ins-del))).map fun i => Action.erase o (n-i-1))
  else if ins > del then
    (List.range' 0 (n-del-start)).map fun i =>
      let k := n-del-i-1
      Action.move o (k+del) (k+ins)
  else []

def place (o : ObjectId) (start : Nat) (items : List Value) :=
  items.zipIdx.map fun (v,i) => Action.assign o (start+i) v

def mutation (o a : ObjectId) (n start del : Nat) (items : List Value) : List Action :=
  removed o a start del ++ [.length a del] ++
  slide o n start del items.length ++ place o start items ++ [.length o (n + items.length - del)]

def copyBefore (o a : ObjectId) (start : Nat) :=
  (List.range' 0 start).map (Action.retain o a)

def newItems (a : ObjectId) (start : Nat) (items : List Value) :=
  items.zipIdx.map fun (v,i) => Action.insert a (start+i) v

def copyAfter (o a : ObjectId) (n start del ins : Nat) :=
  (List.range' 0 (n-start-del)).map fun i =>
    Action.dense o a (start+del+i) (start+ins+i)

def copying (o a : ObjectId) (n start del : Nat) (items : List Value) : List Action :=
  copyBefore o a start ++ newItems a start items ++ copyAfter o a n start del items.length

theorem sparse_offset (dest : Nat) :
    run δ (ArrayFn.copySparse o a start dest del) =
      steps δ ((List.range' 0 del).map fun i => Action.sparse o a (start+i) (dest+i)) := by
  simp only [ArrayFn.copySparse,Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  simp only [Bind.bind,pure,run_bind,run_done,Ecma262.Runtime.ReferenceRecords.followed_success_unit]
  apply loop
  intro i
  simp only [yields,act,run_bind,run_index,hasProperty,run_invoke,
    followed_assoc]
  apply congrArg (followed _)
  funext k
  apply congrArg (followed _)
  funext present
  cases present <;> simp only [Bool.false_eq_true,ite_false,ite_true,run_bind,
    createDataPropertyOrThrow,createDataProperty,check_eq,Runtime.get,run_invoke,
    run_done,run_index,followed_success,followed_assoc]

theorem sparse_eq :
    run δ (ArrayFn.copySparse o a start 0 del) = steps δ (removed o a start del) := by
  simpa only [Nat.zero_add,removed] using sparse_offset (δ := δ) (o := o) (a := a)
    (start := start) (del := del) 0

theorem place_eq :
    run δ (ArrayFn.writeItems o start items) = steps δ (place o start items) := by
  simp only [ArrayFn.writeItems,place,Bind.bind,pure,run_bind,run_done,Ecma262.Runtime.ReferenceRecords.followed_success_unit]
  apply loop
  rintro ⟨v,i⟩
  simp only [yields,act,run_bind,run_index,set_eq,run_done,followed_assoc]

def relocate (o : ObjectId) (n start del ins : Nat) : Program Unit := do
  if ins < del then
    for k in [start:n-del] do ArrayFn.move o (k + del) (k + ins)
    for i in [:n-(n+ins-del)] do deletePropertyOrThrow o (← indexKey (n-i-1))
  else if ins > del then
    for i in [:n-del-start] do
      let k := n - del - i - 1
      ArrayFn.move o (k + del) (k + ins)

theorem relocate_eq :
    run δ (relocate o n start del ins) = steps δ (slide o n start del ins) := by
  simp only [relocate,slide,Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  split
  · rw [append]
    simp only [Bind.bind,pure,run_bind,run_done,Ecma262.Runtime.ReferenceRecords.followed_success_unit]
    congr 1
    · apply loop
      intro k
      simp only [yields,act,run_bind,move_eq,run_done]
    · funext u
      apply loop
      intro i
      simp only [yields,act,run_bind,run_index,deletePropertyOrThrow,check_eq,
        run_done,followed_assoc]
  · split
    · simp only [Bind.bind,pure,run_bind,run_done,Ecma262.Runtime.ReferenceRecords.followed_success_unit]
      apply loop
      intro i
      simp only [yields,act,run_bind,move_eq,run_done]
    · exact run_done _

def reproduce (o a : ObjectId) (n start del : Nat) (items : List Value) : Program Unit := do
  for i in [:start] do
    let k ← indexKey i
    createDataPropertyOrThrow a k (← get o k)
  for (v,i) in items.zipIdx do createDataPropertyOrThrow a (← indexKey (start + i)) v
  for i in [:n-start-del] do
    let dest ← indexKey (start + items.length + i)
    let src ← indexKey (start + del + i)
    createDataPropertyOrThrow a dest (← get o src)

theorem reproduce_eq : run δ (reproduce o a n start del items) =
    steps δ (copying o a n start del items) := by
  simp only [reproduce,copying,copyBefore,newItems,copyAfter,Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,append,
    followed_assoc,Bind.bind,pure,run_bind,run_done,Ecma262.Runtime.ReferenceRecords.followed_success_unit]
  congr 1
  · apply loop
    intro i
    simp only [yields,act,run_bind,run_index,Runtime.get,run_invoke,run_done,
      createDataPropertyOrThrow,createDataProperty,check_eq,followed_assoc]
  · funext u
    congr 1
    · apply loop
      rintro ⟨v,i⟩
      simp only [yields,act,run_bind,run_index,run_done,createDataPropertyOrThrow,
        createDataProperty,check_eq,followed_assoc]
    · funext v
      apply loop
      intro i
      simp only [yields,act,run_bind,run_index,Runtime.get,run_invoke,run_done,
        createDataPropertyOrThrow,createDataProperty,check_eq,followed_assoc]

end Ecma262.Runtime.ArraySplice
