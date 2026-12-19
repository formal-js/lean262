module

public import Ecma262.Runtime.TypedPublic
public import Ecma262.Runtime.ArrayMoves.Algorithms
public import Ecma262.Runtime.Uint8Audit.Shared

@[expose] public section

namespace Ecma262.Runtime.TypedMoves
open ReferenceRecords ArrayMoves
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def walk (step : Nat → Effect Unit) (i : Nat) : Nat → Effect Unit
  | 0 => success ()
  | n+1 => followed (step i) fun _ => walk step (i+1) n

variable {δ : Dispatch} {i n : Nat} {h z : Heap} {step : Nat → Effect Unit}
  {body : Nat → PUnit → Program (ForInStep PUnit)}

theorem run_walk (one : ∀ j, run δ (body j .unit) = yielding (step j)) (value : α) :
    run δ (Program.bind (forIn (List.range' i n) PUnit.unit body)
      (fun _ => .done value)) = followed (walk step i n) (fun _ => success value) := by
  induction n generalizing i with
  | zero => rw [walk,followed_success]; exact run_done _
  | succ n ih =>
    simp only [List.range'_succ,List.forIn_cons,Bind.bind,Program.bind_assoc,walk]
    rw [run_bind,one,yielding,OperatorsAudit.followed_assoc,OperatorsAudit.followed_assoc]
    simp only [followed_success]
    exact congrArg (followed (step i)) (funext fun _ => ih (i := i+1))

theorem walk_ok : walk step i n h z (.ok ()) ↔ Prefix step i n h z := by
  induction n generalizing h i with
  | zero =>
    rw [walk]
    constructor
    · rintro ⟨rfl,_⟩; exact .nil
    · intro a; cases a; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [walk,followed_ok]
    constructor
    · rintro ⟨_,⟨⟩,p,q⟩; exact .cons p (ih.mp q)
    · intro pref
      cases pref with
      | cons p q => exact ⟨_,_,p,ih.mpr q⟩

theorem walk_error :
    walk step i n h z (.error e) ↔
      ∃ j < n, ∃ m, Prefix step i j h m ∧ step (i+j) m z (.error e) := by
  induction n generalizing h i with
  | zero => simp [walk,success]
  | succ n ih =>
    rw [walk,followed_error]
    constructor
    · rintro (bad | ⟨m,⟨⟩,first,rest⟩)
      · exact ⟨0,by omega,h,.nil,bad⟩
      obtain ⟨j,bound,k,part,bad⟩ := ih.mp rest
      exact ⟨j+1,by omega,k,.cons first part,by rwa [show i+(j+1) = i+1+j by omega]⟩
    · rintro ⟨j,bound,m,pref,bad⟩
      cases pref with
      | nil => exact .inl bad
      | @cons _ _ _ j _ first rest =>
        exact .inr ⟨_,_,first,ih.mpr ⟨j,by omega,_,rest,
          by rwa [show i+1+j = i+(j+1) by omega]⟩⟩

/-- On each iteration GetValueFromBuffer and SetValueInBuffer operate on
one uint8. They never decode or re-encode the view's own element type. -/
def byteAt (δ : Dispatch) (src dst : ObjectId) (first dest count : Nat) (back : Bool)
    (i : Nat) : Effect Unit :=
  let off := if back then count-i-1 else i
  followed (run δ (getValueFromBuffer src (first + off) .u8 true .unordered)) fun byte =>
    run δ (setValueInBuffer dst (dest + off) .u8 byte true .unordered)

theorem copy_bytes (src dst : ObjectId) (first dest count : Nat) (back : Bool) :
    run δ (TypedFn.copyBytes src dst first dest count back) =
      walk (byteAt δ src dst first dest count back) 0 count := by
  simp only [TypedFn.copyBytes,Bind.bind,Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  rw [← Ecma262.Runtime.ReferenceRecords.followed_success_unit (walk _ _ _)]
  apply run_walk
  intro j
  simp only [byteAt,yielding,run_bind,pure,run_done,OperatorsAudit.followed_assoc]

end Ecma262.Runtime.TypedMoves
