module

public import Ecma262.Runtime.TypedIndex.Has
public import Ecma262.Runtime.TypedIndex.Fixed
public import Ecma262.Runtime.ArraySearch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedIndex
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (enter)
open TypedConstructors (Abstract)
open TypedPublic (Link publicCall)
open OperatorsAudit (coercion run_coercion followed_assoc)
open ArraySearch (Mode hit miss normalize ascending descending)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn id err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value search arg : Value} {kind : IterKind}
  {c backing : Cell} {i len n : Nat} {k : Key} {z : Extended}
  {view : TypedArraySlots} {b : BufferSlots} {w : TypedWitness}
local notation "dispatch" => ecmaDispatch initial opts host policy

open ArraySearch (keyAt run_clamped run_absolute)
variable {mode : Mode} {indices : List Nat}

/-- The strict searches first issue [[HasProperty]] for a decimal key.
TypedArrayGetElement always performs a separate live validity test. -/
def probe (δ : Dispatch) (o : ObjectId) (mode : Mode) (search : Value) (i : Nat) :=
  let read := followed (getElement δ o (Number.ofInt i)) fun v =>
    success (ArraySearch.compare mode search v)
  match mode with
  | .includes => read
  | .strict => followed (keyAt i) fun k =>
      followed (method δ o (.has k)) fun present =>
        if present then read else success false

/-- The list is in *visit order*, which is descending in lastIndexOf. -/
def scan (δ : Dispatch) (o : ObjectId) (mode : Mode) (search : Value) : List Nat → Effect Value
  | [] => success (miss mode)
  | i :: rest => followed (probe δ o mode search i) fun matched =>
      if matched then success (hit i mode) else scan δ o mode search rest

private abbrev Acc := Option Value × Unit

private def loop (o : ObjectId) (mode : Mode) (search : Value) (indices : List Nat)
    (atIndex : Nat → Nat) : Program Value := do
  let answer ← ForIn.forIn indices ((none,()) : Acc) fun n _ => do
    let i := atIndex n
    match mode with
    | .includes =>
      if search.sameValueZero (← TypedFn.getElement o i) then
        return .done (some (.boolean true),())
      return .yield (none,())
    | .strict =>
      if ← hasProperty o (← indexKey i) then
        if search.isStrictlyEqual (← TypedFn.getElement o i) then
          return .done (some (ArrayFn.number i),())
      return .yield (none,())
  match answer.1 with
  | some result => return result
  | none => return miss mode

private theorem loop_effect (is : List Nat) (atIndex : Nat → Nat) :
    run δ (loop o mode search is atIndex) = scan δ o mode search (is.map atIndex) := by
  induction is with
  | nil =>
    simp only [loop,List.map_nil,List.forIn_nil,Bind.bind,pure,run_bind,run_done,followed_success,scan]
  | cons i is ih =>
    cases mode <;>
      simp only [loop,List.map_cons,List.forIn_cons,Bind.bind,pure,Program.bind_assoc,
        TypedFn.getElement,run_get,hasProperty,run_bind,ArraySearch.run_key,run_invoke,scan,probe,ArraySearch.compare,followed_assoc,
        followed_success]
    · apply congrArg (followed _)
      funext v
      split
      · simp only [run_done,followed_success]; rfl
      · simp only [run_done,followed_success]
        simpa only [loop,Bind.bind,pure,run_bind,TypedFn.getElement,run_done] using ih
    · apply congrArg (followed _)
      funext k
      apply congrArg (followed _)
      funext b
      split
      · simp only [run_bind,run_get,followed_assoc,followed_success]
        apply congrArg (followed _)
        funext v
        split
        · simp only [run_done,followed_success]; rfl
        · simp only [run_done,followed_success]
          simpa only [loop,Bind.bind,pure,run_bind,TypedFn.getElement,hasProperty,run_done] using ih
      · simp only [run_done,followed_success,Bool.false_eq_true,ite_false]
        simpa only [loop,Bind.bind,pure,run_bind,TypedFn.getElement,hasProperty,run_done] using ih

def forward (δ : Dispatch) (r : Realm) (o : ObjectId) (len : Nat)
    (mode : Mode) (search arg : Value) : Effect Value :=
  if len = 0 then success (miss mode)
  else followed (ArraySearch.normalize δ r arg len) fun z =>
    scan δ o mode search (ascending len (z.clamp len))

def backward (δ : Dispatch) (r : Realm) (o : ObjectId) (len : Nat)
    (search : Value) (arg : Option Value) : Effect Value :=
  if len = 0 then success (miss .strict)
  else match arg with
    | none => scan δ o .strict search (descending len)
    | some v => followed (ArraySearch.normalize δ r v len) fun z =>
        scan δ o .strict search (descending (ArrayFn.reverseCount len z))

theorem includes :
    run δ (TypedFn.includes r recv search arg) =
      followed (validate δ recv) fun w =>
        forward δ r w.obj w.length .includes search arg := by
  simp only [TypedFn.includes,Bind.bind,pure,run_bind,run_validate]
  congr 1
  funext w
  let n := w.length
  let obj := w.obj
  simp only [forward]
  split
  · exact run_done _
  simp only [run_bind,run_clamped,followed_assoc,followed_success,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.add_sub_cancel,Nat.div_one]
  apply congrArg (followed _)
  funext z
  have eq := loop_effect (δ := δ) (o := obj) (mode := .includes) (search := search)
    (ascending n (z.clamp n)) id
  rw [List.map_id] at eq
  rw [← run_bind]
  rw [← eq]
  unfold loop
  congr 3
  funext a; rcases a with ⟨_|v,_⟩ <;> rfl

theorem indexOf :
    run δ (TypedFn.indexOf r recv search arg) =
      followed (validate δ recv) fun w =>
        forward δ r w.obj w.length .strict search arg := by
  simp only [TypedFn.indexOf,Bind.bind,pure,run_bind,run_validate]
  congr 1
  funext w
  let n := w.length
  let obj := w.obj
  simp only [forward]
  split
  · exact run_done _
  simp only [run_bind,run_clamped,followed_assoc,followed_success,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.add_sub_cancel,Nat.div_one]
  apply congrArg (followed _)
  funext z
  have eq := loop_effect (δ := δ) (o := obj) (mode := .strict) (search := search)
    (ascending n (z.clamp n)) id
  rw [List.map_id] at eq
  rw [← run_bind]
  rw [← eq]
  unfold loop
  congr 3
  funext a; rcases a with ⟨_|v,_⟩ <;> rfl

theorem lastIndexOf (arg : Option Value) :
    run δ (TypedFn.lastIndexOf r recv search arg) =
      followed (validate δ recv) fun w =>
        backward δ r w.obj w.length search arg := by
  simp only [TypedFn.lastIndexOf,Bind.bind,pure,run_bind,run_validate]
  congr 1
  funext w
  let n := w.length
  let obj := w.obj
  simp only [backward]
  split
  · exact run_done _
  cases arg <;> simp only [run_bind,run_done,run_absolute,followed_success,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  · rw [← run_bind]
    have eq := loop_effect (δ := δ) (o := obj) (mode := .strict) (search := search)
      (List.range' 0 n) (fun i => n - i - 1)
    change _ = scan _ _ _ _ (descending _)
    unfold descending
    rw [← eq]
    unfold loop
    congr 3
    funext a; rcases a with ⟨_|v,_⟩ <;> rfl
  · apply congrArg (followed _)
    funext z
    let m := ArrayFn.reverseCount n z
    rw [← run_bind]
    have eq := loop_effect (δ := δ) (o := obj) (mode := .strict) (search := search)
      (List.range' 0 m) (fun i => m - i - 1)
    change _ = scan _ _ _ _ (descending _)
    unfold descending
    rw [← eq]
    unfold loop
    congr 3
    funext a; rcases a with ⟨_|v,_⟩ <;> rfl

end Ecma262.Runtime.TypedIndex
