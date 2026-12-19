module

public import Ecma262.Runtime.TypedCallbacks.Lists

@[expose] public section

namespace Ecma262.Runtime.TypedCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv ctor items cb thisArg v answer : Value} {i n len next : Nat} {it : IteratorRecord}

open ArrayFn (number callbackAt)
open TypedFn (getElement setElement writeList)

inductive Mode
  | test (all : Bool)
  | each
  | map (target : ObjectId)
  | filter

structure Visit where
  realm : Realm
  obj : ObjectId
  callback : Value
  thisArg : Value
  mode : Mode

variable {a : Visit} {kept : List Value}

/-- Rebase the actual loops to arbitrary starting indices. The public
accumulator lists selected values in source order. In the executable
program, the loop prepends to its reversal. -/
def loop (a : Visit) (i n : Nat) (kept : List Value) : Program Value :=
  match a.mode with
  | .test all => do
    for j in List.range' i n do
      let answer ← callbackAt a.callback a.thisArg a.obj j (← getElement a.obj j)
      if answer.toBoolean a.realm.options.web != all then return .boolean (!all)
    return .boolean all
  | .each => do
    for j in List.range' i n do
      let _ ← callbackAt a.callback a.thisArg a.obj j (← getElement a.obj j)
    return .undefined
  | .map t => do
    for j in List.range' i n do
      let mapped ← callbackAt a.callback a.thisArg a.obj j (← getElement a.obj j)
      setElement a.realm t j mapped
    return .object t
  | .filter => do
    let mut rev := kept.reverse
    for j in List.range' i n do
      let v ← getElement a.obj j
      let answer ← callbackAt a.callback a.thisArg a.obj j v
      if answer.toBoolean a.realm.options.web then rev := v :: rev
    let t ← typedArraySpeciesCreate a.realm a.obj [number rev.length]
    writeList a.realm t rev.reverse

def afterCall (a : Visit) (i : Nat) (v answer : Value) (kept : List Value)
    (rest : List Value → Program Value) : Program Value :=
  match a.mode with
  | .test all =>
    if answer.toBoolean a.realm.options.web != all then .done (.boolean (!all)) else rest kept
  | .each => rest kept
  | .map t => do
    setElement a.realm t i answer
    rest kept
  | .filter => rest (if answer.toBoolean a.realm.options.web then kept ++ [v] else kept)

theorem unroll : loop a i (n+1) kept = (do
    let x ← getElement a.obj i
    let ans ← call a.callback a.thisArg [x,number i,.object a.obj]
    afterCall a i x ans kept (loop a (i+1) n)) := by
  cases a with
  | mk r o cb arg m =>
    cases m <;>
      simp only [loop,List.range'_succ,List.forIn_cons,callbackAt,Bind.bind,Program.bind_assoc] <;>
      congr 1 <;> funext x <;> congr 1 <;> funext ans
    all_goals
      cases yes : ans.toBoolean r.options.web <;>
        simp only [afterCall,yes,↓reduceIte,loop,List.reverse_append,
          List.reverse_singleton,List.cons_append,List.nil_append] <;>
        first | rfl | (split <;> rfl)

def readElement (δ : Dispatch) (obj : ObjectId) (i : Nat) : Effect Value :=
  run δ (typedArrayGetElement obj (.ofInt i))

def finish (δ : Dispatch) (a : Visit) (kept : List Value) : Effect Value :=
  match a.mode with
  | .test all => success (.boolean all)
  | .each => success .undefined
  | .map t => success (.object t)
  | .filter => followed (species δ a.realm a.obj kept.length)
      fun t => emit δ a.realm t .undefined .undefined 0 kept

def react (δ : Dispatch) (a : Visit) (i : Nat) (v answer : Value) (kept : List Value)
    (rest : List Value → Effect Value) : Effect Value :=
  match a.mode with
  | .test all =>
    if answer.toBoolean a.realm.options.web != all then success (.boolean (!all)) else rest kept
  | .each => rest kept
  | .map t => followed (store δ a.realm t i answer) (fun _ => rest kept)
  | .filter => rest (if answer.toBoolean a.realm.options.web then kept ++ [v] else kept)

/-- Each remaining index gets exactly one fresh element read. There is
no HasProperty check or skip when it returns undefined. Call receives
the original view (not its current buffer), the index and the read value. -/
def scan (δ : Dispatch) (a : Visit) (i n : Nat) (kept : List Value) : Effect Value :=
  match n with
  | 0 => finish δ a kept
  | n+1 =>
    followed (readElement δ a.obj i) fun x =>
    followed (dispatchCall δ a.callback a.thisArg [x,.number (.ofInt i),.object a.obj]) fun ans =>
    react δ a i x ans kept (scan δ a (i+1) n)

theorem empty : run δ (loop a i 0 kept) = finish δ a kept := by
  cases a with
  | mk r o cb arg m =>
    cases m
    all_goals first | exact run_done _ | skip
    change run δ (Program.bind (typedArraySpeciesCreate r o [number kept.reverse.length])
      (fun t => writeList r t kept.reverse.reverse)) = _
    simp only [List.length_reverse,List.reverse_reverse,run_bind,run_write]
    rfl

theorem run_loop : run δ (loop a i n kept) = scan δ a i n kept := by
  induction n generalizing kept i with
  | zero => exact empty
  | succ n ih =>
    rw [unroll,scan]
    simp only [Bind.bind,run_bind,run_call]
    apply congrArg (followed _)
    funext x
    apply congrArg (followed _)
    funext ans
    unfold afterCall react
    cases a.mode <;> simp only [run_if,run_done,Bind.bind,run_bind,ih,store,setElement]

end Ecma262.Runtime.TypedCallbacks
