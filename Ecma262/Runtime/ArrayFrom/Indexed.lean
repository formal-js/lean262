module

public import Ecma262.Runtime.ArrayFrom.Iterator

@[expose] public section

namespace Ecma262.Runtime.ArrayFrom
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items mapper thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open ArrayCallbacks (name run_name)
open OperatorsAudit (followed_assoc)

def likeTail (source t : ObjectId) (mapper thisArg : Value) (len i n : Nat) : Program Value := do
  for j in List.range' i n do
    let k ← indexKey j
    let result ← arrayFromMap mapper thisArg (← get source k) j
    createDataPropertyOrThrow t k result
  set t lengthKey (.number (.ofInt len)) true
  return .object t

/-- The array-like branch gets *every* key. A missing property thus
supplies undefined rather than skipping its destination index. No
iterator-close operation applies to this branch. -/
def like (δ : Dispatch) (source t : ObjectId) (mapper thisArg : Value) (len i n : Nat) : Effect Value :=
  match n with
  | 0 => finish δ t len
  | n+1 =>
    followed (name i) fun k =>
    followed (method δ source (.get k (.object source))) fun v =>
    followed (mapped δ mapper thisArg v i) fun answer =>
    followed (define δ t k answer) fun _ =>
    like δ source t mapper thisArg len (i+1) n

theorem like_step :
    likeTail o t mapper thisArg len i (n+1) = (do
      let k ← indexKey i
      let result ← arrayFromMap mapper thisArg (← get o k) i
      createDataPropertyOrThrow t k result
      likeTail o t mapper thisArg len (i+1) n) := by
  simp only [likeTail,List.range'_succ,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

theorem run_like (bound : i+n < 2^53) :
    run δ (likeTail o t mapper thisArg len i n) = like δ o t mapper thisArg len i n := by
  induction n generalizing i with
  | zero => exact run_finish
  | succ n ih =>
    rw [like_step,like]
    simp only [Runtime.get,Bind.bind,run_bind,run_name (i := i) (by omega),run_invoke,
      run_map,run_define,ih (i := i+1) (by omega)]

def ofTail (t : ObjectId) (len i : Nat) (xs : List Value) : Program Value := do
  for (v,j) in xs.zipIdx i do createDataPropertyOrThrow t (← indexKey j) v
  set t lengthKey (.number (.ofInt len)) true
  return .object t

/-- Array.of receives an abstract argument List. It uses 𝔽(k) even for
arguments beyond the exact-integer interval. The relation retains all
permitted Number renderings instead of assuming an unbounded decimal
integer spelling. -/
def property (i : Nat) : Effect Key := fun h final out =>
  final = h ∧ ∃ s, Number.ToString (.ofInt i) decimal s ∧ out = .ok (.str s)

theorem run_property : run δ (indexKey i) = property i := by
  simp only [indexKey,Bind.bind,pure,run_bind,OperatorsAudit.number_string,run_done]
  funext h final out
  apply propext
  constructor
  · rintro (⟨_,_,⟨rfl,⟨s,valid⟩,eq⟩,rfl,ans⟩|⟨_,⟨_,_,bad⟩,_⟩)
    · cases eq; exact ⟨rfl,s,valid,ans⟩
    · contradiction
  · rintro ⟨rfl,s,valid,rfl⟩
    exact .inl ⟨_,⟨s,valid⟩,⟨rfl,_,rfl⟩,rfl,rfl⟩

theorem property_exact (hi : i < 2^53) : property i = name i := by
  rw [← run_property (δ := basic),run_name hi]

def arguments (δ : Dispatch) (t : ObjectId) (len i : Nat) : List Value → Effect Value
  | [] => finish δ t len
  | v :: xs =>
    followed (property i) fun k =>
    followed (define δ t k v) fun _ =>
      arguments δ t len (i+1) xs

theorem of_step :
    ofTail t len i (v :: args) = (do
      createDataPropertyOrThrow t (← indexKey i) v
      ofTail t len (i+1) args) := by
  simp only [ofTail,List.zipIdx_cons,List.forIn_cons,Bind.bind,Program.bind_assoc]
  rfl

theorem run_ofTail : run δ (ofTail t len i args) = arguments δ t len i args := by
  induction args generalizing i with
  | nil => exact run_finish
  | cons v xs ih =>
    rw [of_step,arguments]
    simp only [Bind.bind,run_bind,run_property,run_define,ih]

def ofItems (δ : Dispatch) (r : Realm) (ctor : Value) (xs : List Value) : Effect Value :=
  followed (target δ r ctor (some xs.length)) fun t =>
    arguments δ t xs.length 0 xs

theorem run_of : run δ (arrayOf r ctor args) = ofItems δ r ctor args := by
  change run δ (Program.bind (arrayFromTarget r ctor (some args.length)) (fun t =>
    ofTail t args.length 0 args)) = _
  simp only [run_bind,run_target,run_ofTail,ofItems]

end Ecma262.Runtime.ArrayFrom
