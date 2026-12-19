module

public import Ecma262.Runtime.RegExpReplaceAudit
public import Ecma262.Runtime.ArraySplice.Actions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpSplitAudit
open ReferenceRecords OperatorsAudit
open RegExpReplaceAudit (readLength readKey run_length length_bound)
open RegExpSymbolFn (splitCaptures)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {δ : Dispatch} {r : Realm} {obj a : ObjectId} {h z : Heap}
    {i n atIndex limit count : Nat} {v : Value} {e : Abrupt}

def push (δ : Dispatch) (a : ObjectId) (i : Nat) (v : Value) :=
  ArraySplice.act δ (.insert a i v)

theorem run_push : run δ (RegExpSymbolFn.append a i v) = push δ a i v := by
  simp only [RegExpSymbolFn.append,Bind.bind,run_bind,ArrayMoves.run_index,
    createDataPropertyOrThrow,createDataProperty,ArrayMoves.check_eq,push,ArraySplice.act]

/-- Each Get is followed immediately by a data definition of that
same value. No coercion or filtering is applied to the capture. -/
def transfer (δ : Dispatch) (obj a : ObjectId) (i dest : Nat) : Effect Unit :=
  followed (ArrayMoves.render i) fun k =>
    followed (readKey δ obj k) (push δ a dest)

def copy (δ : Dispatch) (obj a : ObjectId) (i dest : Nat) : Nat → Effect Nat
  | 0 => success dest
  | n+1 => followed (transfer δ obj a i dest) fun _ =>
      copy δ obj a (i+1) (dest+1) n

/-- The internal helper is called only when at least one position
remains. Its equality test occurs *after* incrementing the cursor. -/
def amount (dest limit n : Nat) :=
  if dest < limit then min n (limit-dest) else n

def captures (δ : Dispatch) (r : Realm) (obj a : ObjectId) (dest limit : Nat) : Effect Nat :=
  followed (readLength δ r obj lengthKey) fun len =>
    copy δ obj a 1 dest (amount dest limit (len-1))

private def loop (obj a : ObjectId) (i n dest limit : Nat) : Program Nat := do
  let mut cursor := dest
  for j in List.range' i n do
    RegExpSymbolFn.append a cursor (← Runtime.get obj (← indexKey (j+1)))
    cursor := cursor + 1
    if cursor = limit then return cursor
  return cursor

private theorem run_loop (i n dest : Nat) :
    run δ (loop obj a i n dest limit) =
      copy δ obj a (i+1) dest (amount dest limit n) := by
  induction n generalizing i dest with
  | zero =>
    rw [show amount dest limit 0 = 0 by unfold amount; split <;> omega,copy]
    exact run_done _
  | succ n ih =>
    by_cases endpoint : dest+1 = limit
    · rw [show amount dest limit (n+1) = 1 by unfold amount; split <;> omega,copy,copy]
      simp only [loop,List.range'_succ,List.forIn_cons,Bind.bind,pure,Program.bind_assoc,
        transfer,readKey,Runtime.get,followed_assoc,endpoint,ite_true,run_bind,ArrayMoves.run_index,
        run_invoke,run_push,run_done,followed_success]
    rw [show amount dest limit (n+1) = amount (dest+1) limit n + 1 by
      unfold amount; split <;> split <;> omega,copy]
    simp only [loop,List.range'_succ,List.forIn_cons,Bind.bind,pure,Program.bind_assoc,
      transfer,readKey,Runtime.get,followed_assoc]
    rw [run_bind,ArrayMoves.run_index]
    congr 1; funext key
    rw [run_bind,run_invoke]
    congr 1; funext value
    rw [run_bind,run_push]
    congr 1; funext u
    simp only [endpoint,ite_false]
    exact ih (i+1) (dest+1)

theorem run_captures :
    run δ (splitCaptures r obj a atIndex limit) = captures δ r obj a atIndex limit := by
  have len : run δ (lengthOfArrayLike r obj) = readLength δ r obj lengthKey := run_length
  simp only [splitCaptures,captures,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Bind.bind]
  rw [run_bind,len]
  congr 1; funext size
  exact run_loop 0 (size-1) atIndex

theorem copied (ran : copy δ obj a i atIndex n h z (.ok count)) : count = atIndex+n := by
  induction n generalizing i atIndex h with
  | zero => exact Except.ok.inj ran.2
  | succ n ih =>
    obtain ⟨_,_,_,tail⟩ := followed_ok.mp ran
    rw [ih tail]; omega

theorem capture_count (space : atIndex < limit)
    (ran : captures δ r obj a atIndex limit h z (.ok count)) :
    atIndex ≤ count ∧ count ≤ limit ∧
      ∃ mid len, readLength δ r obj lengthKey h mid (.ok len) ∧ len < 2^53 ∧
        count = min (atIndex+(len-1)) limit := by
  obtain ⟨mid,len,read,copy⟩ := followed_ok.mp ran
  have size := copied copy
  rw [amount,ite_eq_left space] at size
  exact ⟨by omega,by omega,_,_,read,length_bound read,by omega⟩

/-- An abrupt capture walk is exactly a prefix of successful raw transfers
and a failed next transfer. All heap effects up to that failure are retained. -/
theorem copy_error : copy δ obj a i atIndex n h z (.error e) ↔
    ∃ j < n, ∃ mid, copy δ obj a i atIndex j h mid (.ok (atIndex+j)) ∧
      transfer δ obj a (i+j) (atIndex+j) mid z (.error e) := by
  induction n generalizing i atIndex h with
  | zero => simp [copy,success]
  | succ n ih =>
    constructor
    · intro err
      rcases followed_error.mp err with fail | ⟨mid,u,ok,tail⟩
      · exact ⟨0,by omega,h,⟨rfl,rfl⟩,fail⟩
      obtain ⟨j,lt,fin,front,last⟩ := ih.mp tail
      rw [Nat.add_right_comm i, Nat.add_right_comm atIndex] at last
      rw [Nat.add_right_comm atIndex] at front
      exact ⟨j+1,by omega,fin,followed_ok.mpr ⟨mid,u,ok,front⟩,last⟩
    · rintro ⟨_|j,lt,mid,pre,err⟩
      · cases pre.1
        exact followed_error.mpr (.inl err)
      obtain ⟨first,u,ok,front⟩ := followed_ok.mp pre
      rw [show atIndex+j.succ = atIndex+1+j by omega] at front err
      rw [show i+j.succ = i+1+j by omega] at err
      exact followed_error.mpr (.inr ⟨first,(),ok,ih.mpr ⟨j,by omega,mid,front,err⟩⟩)

theorem captures_order (space : atIndex < limit) {out : Outcome Nat} :
    captures δ r obj a atIndex limit h z out ↔
      (∃ err, out = .error err ∧ readLength δ r obj lengthKey h z (.error err)) ∨
      ∃ mid len, readLength δ r obj lengthKey h mid (.ok len) ∧ len < 2^53 ∧
        copy δ obj a 1 atIndex (min (len-1) (limit-atIndex)) mid z out := by
  simp only [captures,amount,space,ite_true,followed]
  constructor
  · rintro (⟨m,l,read,c⟩ | ⟨err,read,rfl⟩)
    · exact .inr ⟨m,l,read,length_bound read,c⟩
    · exact .inl ⟨err,rfl,read⟩
  · rintro (⟨err,rfl,read⟩ | ⟨m,l,read,_,c⟩)
    · exact .inr ⟨err,read,rfl⟩
    · exact .inl ⟨m,l,read,c⟩

end Ecma262.Runtime.RegExpSplitAudit
