module

public import Ecma262.Runtime.TypedCallbacks.Prototype
public import Ecma262.Runtime.TypedIndex.Validation

@[expose] public section

namespace Ecma262.Runtime.TypedCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items cb thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open OperatorsAudit (followed_assoc)

structure Report where
  value : Value
  answer : Value

variable {a : Visit} {x : Report} {log before after : List Report} {kept : List Value}
  {e : Abrupt}

def stop (a : Visit) (x : Report) : Option Bool :=
  match a.mode with
  | .test all => if x.answer.toBoolean a.realm.options.web != all then some (!all) else none
  | _ => none

def select (a : Visit) (x : Report) : List Value :=
  match a.mode with
  | .filter => if x.answer.toBoolean a.realm.options.web then [x.value] else []
  | _ => []

def write (δ : Dispatch) (a : Visit) (i : Nat) (answer : Value) : Effect Unit :=
  match a.mode with
  | .map t => store δ a.realm t i answer
  | _ => success ()

/-- Each trip through a continuing loop performs a fresh validity test,
a callback and, only for map, conversion and a conditional write. -/
def step (δ : Dispatch) (a : Visit) (i : Nat) : Effect Report :=
  followed (TypedIndex.getElement δ a.obj (.ofInt i)) fun v =>
  followed (dispatchCall δ a.callback a.thisArg [v,.number (.ofInt i),.object a.obj]) fun ans =>
  followed (write δ a i ans) fun _ => success ⟨v,ans⟩

theorem step_iff : step δ a i h final (.ok x) ↔
    ∃ m z, Runs δ h (typedArrayGetElement a.obj (.ofInt i)) m (.ok x.value) ∧
      Runs δ m (call a.callback a.thisArg [x.value,.number (.ofInt i),.object a.obj]) z (.ok x.answer) ∧
      write δ a i x.answer z final (.ok ()) := by
  simp only [step,followed_ok,← TypedIndex.run_get,← run_call,success,run]
  constructor
  · rintro ⟨m,y,read,z,ans,cb,_,_,put,rfl,eq⟩
    cases eq
    exact ⟨_,_,read,cb,put⟩
  · rintro ⟨m,z,read,cb,put⟩
    exact ⟨_,_,read,_,_,cb,_,_,put,rfl,rfl⟩

theorem step_failed : step δ a i h final (.error e) ↔
    TypedIndex.getElement δ a.obj (.ofInt i) h final (.error e) ∨
    ∃ m v, TypedIndex.getElement δ a.obj (.ofInt i) h m (.ok v) ∧
      (Runs δ m (call a.callback a.thisArg [v,.number (.ofInt i),.object a.obj]) final (.error e) ∨
      ∃ z ans t, Runs δ m (call a.callback a.thisArg [v,.number (.ofInt i),.object a.obj]) z (.ok ans) ∧
        a.mode = .map t ∧ TypedIndex.setElement δ a.realm t (.ofInt i) ans z final (.error e)) := by
  cases m : a.mode <;>
    simp [step,followed_error,← run_call,write,m,store,TypedIndex.run_set,success,run]

theorem scan_succ : scan δ a i (n+1) kept =
    followed (step δ a i) fun x =>
      match stop a x with
      | some b => success (.boolean b)
      | none => scan δ a (i+1) n (kept ++ select a x) := by
  simp only [scan,step,followed_assoc,followed_success,readElement,TypedIndex.run_get]
  apply congrArg (followed _)
  funext v
  apply congrArg (followed _)
  funext ans
  cases m : a.mode <;> cases yes : ans.toBoolean a.realm.options.web <;>
    simp only [react,m,stop,select,write,yes,Bool.false_eq_true,↓reduceIte,followed_success,List.append_nil] <;>
    first | rfl | (split <;> rfl)

/-- Only successful, nondecisive visits can precede another index. -/
inductive Prefix (δ : Dispatch) (a : Visit) : Nat → Heap → List Report → Heap → Prop
  | nil {i : Nat} {h : Heap} : Prefix δ a i h [] h
  | cons {i : Nat} {h m last : Heap} {x : Report} {xs : List Report}
      (seen : step δ a i h m (.ok x)) (more : stop a x = none)
      (tail : Prefix δ a (i+1) m xs last) : Prefix δ a i h (x :: xs) last

inductive Exit (δ : Dispatch) (a : Visit) :
    Nat → Nat → List Value → Heap → Heap → Outcome Value → Prop
  | exhausted {i : Nat} {h : Heap} {kept : List Value}
      (last : finish δ a kept h f out) : Exit δ a i 0 kept h f out
  | decisive {i n : Nat} {x : Report} {h : Heap} {kept : List Value}
      (seen : step δ a i h m (.ok x)) (last : stop a x = some b) :
      Exit δ a i (n+1) kept h m (.ok (.boolean b))
  | failed {e : Abrupt} {i n : Nat} {h : Heap} {kept : List Value}
      (bad : step δ a i h m (.error e)) : Exit δ a i (n+1) kept h m (.error e)

theorem Exit.run (last : Exit δ a i n kept h final out) :
    scan δ a i n kept h final out := by
  cases last with
  | exhausted act => exact act
  | decisive seen last =>
    rw [scan_succ]
    exact .inl ⟨_,_,seen,by simp only [last]; exact ⟨rfl,rfl⟩⟩
  | failed bad => rw [scan_succ]; exact .inr ⟨_,bad,rfl⟩

theorem Prefix.run (steps : Prefix δ a i h log mid)
    (rest : scan δ a (i+log.length) n (kept ++ log.flatMap (select a)) mid final out) :
    scan δ a i (log.length+n) kept h final out := by
  induction steps generalizing kept with
  | nil => simpa using rest
  | cons seen more _ ih =>
    rw [List.length_cons,Nat.succ_add,scan_succ]
    refine .inl ⟨_,_,seen,?_⟩
    simp only [more]
    apply ih
    simpa only [List.length_cons,List.flatMap_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm 1] using rest

theorem scan_iff : scan δ a i len kept h final out ↔
    ∃ log mid, log.length ≤ len ∧ Prefix δ a i h log mid ∧
      Exit δ a (i+log.length) (len-log.length) (kept ++ log.flatMap (select a)) mid final out := by
  constructor
  · induction len generalizing i kept h with
    | zero =>
      intro last
      exact ⟨[],_,Nat.le_refl _,.nil,by simpa using
        (Exit.exhausted (i := i) (a := a) (kept := kept) last)⟩
    | succ n ih =>
      rw [scan_succ]
      rintro (⟨m,x,seen,rest⟩|⟨_,bad,rfl⟩)
      · cases last : stop a x with
        | some b =>
          simp only [last] at rest
          obtain ⟨rfl,rfl⟩ := rest
          refine ⟨[],_,Nat.zero_le _,.nil,?_⟩
          simp only [List.flatMap_nil,List.append_nil,List.length_nil,Nat.add_zero,Nat.sub_zero]
          exact .decisive seen last
        | none =>
          simp only [last] at rest
          obtain ⟨xs,mid,size,tail,done⟩ := ih rest
          refine ⟨x :: xs,mid,Nat.succ_le_succ size,.cons seen last tail,?_⟩
          simpa only [List.length_cons,List.flatMap_cons,List.append_assoc,Nat.succ_sub_succ_eq_sub,
            Nat.add_assoc,Nat.add_comm 1] using done
      · refine ⟨[],_,Nat.zero_le _,.nil,?_⟩
        simp only [List.flatMap_nil,List.append_nil,List.length_nil,Nat.add_zero,Nat.sub_zero]
        exact .failed bad
  · rintro ⟨log,mid,size,trail,last⟩
    simpa only [Nat.add_sub_of_le size] using trail.run last.run

end Ecma262.Runtime.TypedCallbacks
