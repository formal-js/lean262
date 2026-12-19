module

public import Ecma262.Runtime.ArrayCallbacks.Loops
public import Ecma262.Runtime.ArrayPublic.Receiver

@[expose] public section

namespace Ecma262.Runtime.ArrayCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv cb thisArg v answer : Value} {i n len next : Nat}

open OperatorsAudit (followed_assoc)
variable {a : Visit} {key : Key}

/-- A name is the canonical decimal expansion, independent of the host's
choice among permitted Number-to-String conversions. -/
def name (i : Nat) : Effect Key := fun h final out =>
  final = h ∧ ∃ k, out = .ok k ∧ Index.Spelling k i

theorem run_name (small : i < 2^53) : run δ (indexKey i) = name i := by
  funext h final out
  apply propext
  rw [run,Index.index_key_iff (fun _ _ => false) _ _ _ _ small]
  simp only [name,Index.integer_iff,small,and_true]

inductive Report
  | hole (key : Key)
  | hit (key : Key) (value answer : Value)

/-- Read from the heap left by the previous step. HasProperty may itself
change the heap. Only a positive answer gets a Get and a callback. -/
def probe (δ : Dispatch) (a : Visit) (i : Nat) : Effect Report :=
  followed (name i) fun k =>
  followed (run δ (hasProperty a.obj k)) fun present =>
    if present then
      followed (run δ (get a.obj k)) fun v =>
      followed (run δ (call a.callback a.thisArg [v,.number (.ofInt i),.object a.obj])) fun answer =>
      success (.hit k v answer)
    else success (.hole k)

def stop (a : Visit) : Report → Option Bool
  | .hole _ => none
  | .hit _ _ answer => match a.mode with
    | .test all => if answer.toBoolean a.realm.options.web != all then some (!all) else none
    | _ => none

def selected (a : Visit) : Report → Bool
  | .hole _ => false
  | .hit _ _ answer => match a.mode with
    | .filter _ => answer.toBoolean a.realm.options.web
    | _ => false

/-- Map writes the callback answer at the source key. Filter writes the
value read *before* the callback at the next dense destination index. -/
def write (δ : Dispatch) (a : Visit) (next : Nat) : Report → Effect Unit
  | .hole _ => success ()
  | .hit k v answer => match a.mode with
    | .map t => run δ (createDataPropertyOrThrow t k answer)
    | .filter t => if answer.toBoolean a.realm.options.web then
        followed (name next) fun dest => run δ (createDataPropertyOrThrow t dest v)
      else success ()
    | _ => success ()

/-- The destination counter changes only on successful selected filter
writes. The loop stops immediately on the first decisive quantifier result. -/
def scan (δ : Dispatch) (a : Visit) (i n next : Nat) : Effect Value :=
  match n with
  | 0 => success a.mode.finish
  | n+1 =>
    followed (probe δ a i) fun report =>
    followed (write δ a next report) fun _ =>
    match stop a report with
    | some b => success (.boolean b)
    | none => scan δ a (i+1) n (next + (selected a report).toNat)

theorem run_after (small : next < 2^53) (rest : Nat → Program Value) :
    run δ (afterCall a key v answer next rest) =
    followed (write δ a next (.hit key v answer)) fun _ =>
    match stop a (.hit key v answer) with
    | some b => success (.boolean b)
    | none => run δ (rest (next + (selected a (.hit key v answer)).toNat)) := by
  cases a with
  | mk r o cb arg m =>
    cases m <;>
      simp only [afterCall,write,stop,selected,Bind.bind,run_bind,followed_success]
    all_goals first | rfl | skip
    · split <;> first | rfl | exact run_done _
    · cases q : answer.toBoolean r.options.web
      · change _ = followed (success ()) _
        rw [followed_success]; rfl
      · simp only [↓reduceIte,run_bind,run_name small,followed_assoc]; rfl

theorem run_step (source : i < 2^53) (dest : next < 2^53) (rest : Nat → Program Value) :
    run δ (step a i next rest) =
    followed (probe δ a i) fun report =>
    followed (write δ a next report) fun _ =>
    match stop a report with
    | some b => success (.boolean b)
    | none => run δ (rest (next + (selected a report).toNat)) := by
  simp only [step,probe,Bind.bind,run_bind,run_name source,followed_assoc]
  apply congrArg (followed _)
  funext k
  apply congrArg (followed _)
  funext present
  cases present
  · change run δ (rest next) = followed (success _) _
    rw [followed_success,write,followed_success]
    rfl
  · simp only [↓reduceIte,followed_assoc,followed_success,run_bind,run_after dest,ArrayFn.number]

theorem run_loop (limit : i + n < 2^53) (cursor : next ≤ i) :
    run δ (loop a i n next) = scan δ a i n next := by
  induction n generalizing i next with
  | zero => rw [empty,run_done,scan]
  | succ n ih =>
    rw [unroll,run_step (by omega) (by omega),scan]
    apply congrArg (followed _)
    funext rep
    apply congrArg (followed _)
    funext u
    split
    · rfl
    · apply ih (by omega)
      cases selected a rep <;> simp [Bool.toNat] <;> omega

end Ecma262.Runtime.ArrayCallbacks
