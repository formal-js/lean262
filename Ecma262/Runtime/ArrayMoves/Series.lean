module

public import Ecma262.Runtime.ArrayMoves.Effects

@[expose] public section

namespace Ecma262.Runtime.ArrayMoves
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- At each index there is exactly one effect. Completion returns the
specified object, including for empty ranges. -/
def series (step : Nat → Effect Unit) (result : ObjectId) (i : Nat) : Nat → Effect Value
  | 0 => success (.object result)
  | n+1 => followed (step i) fun _ => series step result (i+1) n

variable {δ : Dispatch} {step : Nat → Effect Unit} {o : ObjectId}
  {i n : Nat} {h z : Heap} {body : Nat → PUnit → Program (ForInStep PUnit)}

def yielding (stage : Effect Unit) : Effect (ForInStep PUnit) :=
  followed stage fun _ => success (.yield .unit)

theorem run_series (one : ∀ j, run δ (body j .unit) = yielding (step j)) :
    run δ (Program.bind (forIn (List.range' i n) PUnit.unit body)
      (fun _ => .done (.object o : Value))) = series step o i n := by
  induction n generalizing i with
  | zero => exact run_done _
  | succ n ih =>
    simp only [List.range'_succ,List.forIn_cons,Bind.bind,Program.bind_assoc,series]
    rw [run_bind,one,yielding,OperatorsAudit.followed_assoc]
    simp only [followed_success]
    exact congrArg (followed (step i)) (funext fun _ => ih (i := i+1))


/-- Exactly the successful prefix from i, with the heap threaded through
each normal completion. Even an abrupt algorithm has such a prefix. -/
inductive Prefix (step : Nat → Effect Unit) : Nat → Nat → Heap → Heap → Prop
  | nil {i : Nat} {h : Heap} : Prefix step i 0 h h
  | cons {i : Nat} {h m : Heap} {n : Nat} {z : Heap} (first : step i h m (.ok ())) (rest : Prefix step (i+1) n m z) :
    Prefix step i (n+1) h z

theorem series_ok :
    series step o i n h z (.ok v) ↔ v = .object o ∧ Prefix step i n h z := by
  induction n generalizing h i with
  | zero =>
    rw [series]
    constructor
    · rintro ⟨rfl,eq⟩
      exact ⟨Except.ok.inj eq,.nil⟩
    · rintro ⟨rfl,x⟩
      cases x
      exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [series,followed_ok]
    constructor
    · rintro ⟨m,⟨⟩,first,rest⟩
      obtain ⟨rfl,later⟩ := ih.mp rest
      exact ⟨rfl,.cons first later⟩
    · rintro ⟨rfl,x⟩
      cases x with
      | cons first rest => exact ⟨_,_,first,ih.mpr ⟨rfl,rest⟩⟩

theorem series_error :
    series step o i n h z (.error e) ↔
      ∃ j < n, ∃ m, Prefix step i j h m ∧ step (i+j) m z (.error e) := by
  induction n generalizing h i with
  | zero => simp [series,success]
  | succ n ih =>
    rw [series,followed_error]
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

end Ecma262.Runtime.ArrayMoves
