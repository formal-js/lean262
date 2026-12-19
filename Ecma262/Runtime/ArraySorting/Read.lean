module

public import Ecma262.Runtime.ArraySorting.Comparison

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArraySorting
open ReferenceRecords OperatorsAudit ArrayMoves
open Ecma262.Runtime.Sort (Holes)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {o : ObjectId} {holes : Holes} {i n : Nat} {h z : Heap}
  {values acc : List Value} {picked : Option Value} {err : Abrupt}

/-- An absent property is different from a present undefined value.
The copy operation never calls HasProperty. -/
def fetch (δ : Dispatch) (o : ObjectId) (holes : Holes) (i : Nat) : Effect (Option Value) :=
  followed (render i) fun key =>
  let read := followed (method δ o (.get key (.object o))) fun v => success (some v)
  match holes with
  | .skip => followed (method δ o (.has key)) fun present =>
      if present then read else success none
  | .readThrough => read

def gather (δ : Dispatch) (o : ObjectId) (holes : Holes) (i : Nat) :
    Nat → List Value → Effect (List Value)
  | 0, acc => success acc
  | n+1, acc => followed (fetch δ o holes i) fun picked =>
      gather δ o holes (i+1) n (acc ++ picked.toList)

private def body (o : ObjectId) (holes : Holes) (i : Nat) (acc : List Value) :
    Program (ForInStep (List Value)) := do
  let k ← indexKey i
  let present ← match holes with
    | .skip => hasProperty o k
    | .readThrough => pure true
  if present then return .yield ((← get o k) :: acc)
  return .yield acc

private theorem one : run δ (body o holes i acc) =
    followed (fetch δ o holes i) fun picked => success (.yield (picked.toList ++ acc)) := by
  cases holes <;> simp only [body,fetch,Bind.bind,pure,run_bind,run_index,run_if,run_done,
    Runtime.get,hasProperty,run_invoke,followed_assoc,followed_success,ite_true]
  · congr 1
    funext k
    congr 1
    funext present
    cases present <;> simp only [Bool.false_eq_true,ite_false,ite_true,followed_assoc,followed_success]
    all_goals rfl
  · rfl

private theorem traverse (i n : Nat) (acc : List Value) :
    run δ (Program.bind (forIn (List.range' i n) acc (body o holes)) (fun rev => .done rev.reverse)) =
    gather δ o holes i n acc.reverse := by
  induction n generalizing i acc with
  | zero => exact run_done _
  | succ n ih =>
    simp only [List.range'_succ,List.forIn_cons,Bind.bind,Program.bind_assoc,gather]
    rw [run_bind,one,followed_assoc]
    simp only [followed_success]
    congr 1
    funext selected
    cases selected with
    | none => simpa only [Option.toList,List.nil_append,List.append_nil] using ih (i+1) acc
    | some v => simpa only [Option.toList,List.singleton_append,List.reverse_cons] using ih (i+1) (v::acc)

theorem collect_eq :
    run δ (Sort.collect o n holes) = gather δ o holes 0 n [] := by
  simp only [Sort.collect,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  exact traverse 0 n []

/-- Includes missed reads in the prefix, without appending a value. -/
inductive Reads (δ : Dispatch) (o : ObjectId) (holes : Holes) :
    Nat → Nat → Heap → Heap → List Value → Prop
  | nil {i : Nat} {h : Heap} : Reads δ o holes i 0 h h []
  | cons {i n : Nat} {h m z : Heap} {picked : Option Value} {tail : List Value}
      (first : fetch δ o holes i h m (.ok picked))
      (more : Reads δ o holes (i+1) n m z tail) :
      Reads δ o holes i (n+1) h z (picked.toList ++ tail)

theorem gather_ok :
    gather δ o holes i n acc h z (.ok values) ↔
    ∃ xs, Reads δ o holes i n h z xs ∧ values = acc ++ xs := by
  induction n generalizing i acc h with
  | zero =>
    constructor
    · rintro ⟨rfl,eq⟩; cases eq; exact ⟨[],.nil,(List.append_nil _).symm⟩
    · rintro ⟨_,rs,rfl⟩; cases rs; exact ⟨rfl,by rw [List.append_nil]⟩
  | succ n ih =>
    rw [gather,followed_ok]
    constructor
    · rintro ⟨m,choice,first,rest⟩
      obtain ⟨xs,reads,rfl⟩ := ih.mp rest
      exact ⟨_,.cons first reads,List.append_assoc ..⟩
    · rintro ⟨_,rs,rfl⟩
      cases rs with
      | cons first rest => exact ⟨_,_,first,ih.mpr ⟨_,rest,(List.append_assoc ..).symm⟩⟩

theorem collect_ok :
    Runs δ h (Sort.collect o n holes) z (.ok values) ↔ Reads δ o holes 0 n h z values := by
  change run δ _ _ _ _ ↔ _
  rw [collect_eq,gather_ok]
  simp

theorem gather_error :
    gather δ o holes i n acc h z (.error err) ↔
      ∃ j < n, ∃ m xs, Reads δ o holes i j h m xs ∧ fetch δ o holes (i+j) m z (.error err) := by
  induction n generalizing i acc h with
  | zero => simp [gather,success]
  | succ n ih =>
    rw [gather,followed_error]
    constructor
    · rintro (error|⟨_,_,first,rest⟩)
      · exact ⟨0,by omega,_,_,.nil,error⟩
      obtain ⟨j,lt,m,xs,rs,bad⟩ := ih.mp rest
      exact ⟨j+1,by omega,_,_,.cons first rs,by rwa [show i+(j+1) = i+1+j by omega]⟩
    · rintro ⟨j,lt,m,xs,rs,bad⟩
      cases rs with
      | nil => exact .inl bad
      | @cons i j _ _ _ _ tail first rest =>
        exact .inr ⟨_,_,first,ih.mpr ⟨j,by omega,m,tail,rest,
          by rw [show i+1+j = i+(j+1) by omega]; exact bad⟩⟩

theorem collect_error :
    Runs δ h (Sort.collect o n holes) z (.error err) ↔
      ∃ j < n, ∃ m xs, Reads δ o holes 0 j h m xs ∧ fetch δ o holes j m z (.error err) := by
  change run δ _ _ _ _ ↔ _
  simp only [collect_eq,gather_error,Nat.zero_add]

theorem Reads.length (reads : Reads δ o holes i n h z values) :
    values.length ≤ n ∧ (holes = .readThrough → values.length = n) := by
  induction reads with
  | nil => simp
  | @cons i n h m z picked tail first rest ih =>
    cases picked with
    | some v => simp [ih.1]; intro same; exact ih.2 same
    | none =>
      simp only [Option.toList,List.nil_append]
      refine ⟨by omega,?_⟩
      intro same
      subst holes
      simp [fetch,followed_ok,success] at first

end Ecma262.Runtime.ArraySorting
