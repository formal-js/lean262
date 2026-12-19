module

public import Ecma262.SumProof.Iterator
public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.SumProof
open Conventions Math.Precise
set_option maxRecDepth 4096

abbrev State := Math.Sum × Nat
abbrev Reply := State ⊕ Value

def state (xs : List Number) : State := (summary xs,xs.length)

def afterRead (r : Realm) (it : IteratorRecord) (st : State)
    (next : Option Value) : Program Reply :=
  match Math.sumPreciseStep st.1 st.2 next with
  | .done n => .done (.inr (.number n))
  | .closeWith err => closeWithError r it err
  | .requestNext s count => .done (.inl (s,count))

def advance (r : Realm) (it : IteratorRecord) (st : State) : Program Reply :=
  Program.bind (it.takeValue r) (afterRead r it st)

/-- One call to IteratorStepValue. Count overflow and invalid values
close the iterator, while failure during the call does not. -/
inductive Event (δ : Dispatch) (r : Realm) (it : IteratorRecord) (xs : List Number)
    (h : Heap) : Heap → Outcome Reply → Prop where
  | done (read : Runs δ h (readNext r it) h' (.ok none))
      (exact : Correct xs n) : Event δ r it xs h h' (.ok (.inr (.number n)))
  | failed (read : Runs δ h (readNext r it) h' (.error err)) :
      Event δ r it xs h h' (.error err)
  | full (read : Runs δ h (readNext r it) mid (.ok (some v))) (overflow : limit ≤ xs.length)
      (fresh : mid.objects obj = none)
      (close : Runs δ (mid.set obj (errorCell (r.errorProto (.native .rangeError))))
        (cleanup r it) h' answer) :
      Event δ r it xs h h' (.error (.thrown (.object obj)))
  | invalid (read : Runs δ h (readNext r it) mid (.ok (some v))) (room : xs.length < limit)
      (bad : v.kind ≠ .number) (fresh : mid.objects obj = none)
      (close : Runs δ (mid.set obj (errorCell (r.errorProto (.native .typeError))))
        (cleanup r it) h' answer) :
      Event δ r it xs h h' (.error (.thrown (.object obj)))
  | more (read : Runs δ h (readNext r it) h' (.ok (some (.number n))))
      (room : xs.length < limit) :
      Event δ r it xs h h' (.ok (.inl (state (xs ++ [n]))))

section
variable {r : Realm} {it : IteratorRecord} {δ : Dispatch} {h h' : Heap}
  {xs : List Number}

theorem event_iff :
    Runs δ h (advance r it (state xs)) h' out ↔ Event δ r it xs h h' out := by
  rw [advance,take_value,question_iff]
  constructor
  · rintro (⟨mid,next,read,tail⟩ | ⟨err,read,rfl⟩)
    · cases next with
      | none =>
        cases tail
        exact .done read ((correct_iff _ _).mpr rfl)
      | some v =>
        unfold afterRead state at tail
        dsimp only at tail
        by_cases full : limit ≤ xs.length
        · rw [range_first _ _ v full] at tail
          obtain ⟨obj,fresh,rfl,_,close⟩ := (close_error_iff _ _ _ _).mp tail
          exact .full read full fresh close
        have room := Nat.lt_of_not_le full
        by_cases kind : v.kind = .number
        · obtain ⟨x,rfl⟩ : ∃ x, v = .number x := by cases v <;> simp_all [Value.kind]
          rw [accepted _ x room] at tail
          cases tail
          exact .more read room
        · rw [reject_nonnumeric _ _ v room kind] at tail
          obtain ⟨obj,fresh,rfl,_,close⟩ := (close_error_iff _ _ _ _).mp tail
          exact .invalid read room kind fresh close
    · exact .failed read
  · intro evt
    cases evt with
    | done read exact =>
      rw [← (correct_iff _ _).mp exact]
      exact .inl ⟨_,_,read,.done⟩
    | failed read => exact .inr ⟨_,read,rfl⟩
    | full read overflow fresh close =>
      refine .inl ⟨_,_,read,?_⟩
      simp only [afterRead,state,range_first _ _ _ overflow]
      exact (close_error_iff _ _ _ _).mpr ⟨_,fresh,rfl,_,close⟩
    | invalid read room bad fresh close =>
      refine .inl ⟨_,_,read,?_⟩
      simp only [afterRead,state,reject_nonnumeric _ _ _ room bad]
      exact (close_error_iff _ _ _ _).mpr ⟨_,fresh,rfl,_,close⟩
    | more read room =>
      refine .inl ⟨_,_,read,?_⟩
      simp only [afterRead,state,accepted _ _ room]
      exact .done

end

/-- A complete traversal carries the prior Number values in source order.
It records effects and exceptions in the actual heaps, and its result uses
the single mathematical rounding of the entire list. -/
inductive Traverse (δ : Dispatch) (r : Realm) (it : IteratorRecord) :
    List Number → Heap → Heap → Outcome Value → Prop where
  | done (read : Runs δ h (readNext r it) h' (.ok none))
      (exact : Correct xs n) : Traverse δ r it xs h h' (.ok (.number n))
  | failed (read : Runs δ h (readNext r it) h' (.error err)) :
      Traverse δ r it xs h h' (.error err)
  | full (read : Runs δ h (readNext r it) mid (.ok (some v))) (overflow : limit ≤ xs.length)
      (fresh : mid.objects obj = none)
      (close : Runs δ (mid.set obj (errorCell (r.errorProto (.native .rangeError))))
        (cleanup r it) h' answer) :
      Traverse δ r it xs h h' (.error (.thrown (.object obj)))
  | invalid (read : Runs δ h (readNext r it) mid (.ok (some v))) (room : xs.length < limit)
      (bad : v.kind ≠ .number) (fresh : mid.objects obj = none)
      (close : Runs δ (mid.set obj (errorCell (r.errorProto (.native .typeError))))
        (cleanup r it) h' answer) :
      Traverse δ r it xs h h' (.error (.thrown (.object obj)))
  | more (read : Runs δ h (readNext r it) mid (.ok (some (.number n))))
      (room : xs.length < limit) (tail : Traverse δ r it (xs ++ [n]) mid h' out) :
      Traverse δ r it xs h h' out

variable {r : Realm} {it : IteratorRecord} {δ : Dispatch} {h h' : Heap}
  {xs : List Number} {out : Outcome Value}

theorem Traverse.repeats (t : Traverse δ r it xs h h' out) :
    Repeats δ h (state xs) (advance r it) h' out := by
  induction t with
  | done read exact => exact .stop (event_iff.mpr (.done read exact))
  | failed read => exact .abrupt (event_iff.mpr (.failed read))
  | full read overflow fresh close => exact .abrupt (event_iff.mpr (.full read overflow fresh close))
  | invalid read room bad fresh close => exact .abrupt (event_iff.mpr (.invalid read room bad fresh close))
  | more read room _ ih => exact .more (event_iff.mpr (.more read room)) ih

/-- The specified count bound, with no extra iteration budget, suffices to
invert the interpreter loop. Even at the bound the iterator is read once
to distinguish exhaustion, a thrown exception and an excessive value. -/
theorem traverse_of_repeats {h : Heap} {xs : List Number}
    (loop : Repeats δ h (state xs) (advance r it) h' out) :
    Traverse δ r it xs h h' out := by
  cases loop with
  | stop run =>
    cases event_iff.mp run with
    | done read exact => exact .done read exact
  | abrupt run =>
    cases event_iff.mp run with
    | failed read => exact .failed read
    | full read overflow fresh close => exact .full read overflow fresh close
    | invalid read room bad fresh close => exact .invalid read room bad fresh close
  | more run tail =>
    cases event_iff.mp run with
    | more read room => exact .more read room (traverse_of_repeats tail)
termination_by limit - xs.length
decreasing_by simp; omega

theorem loop_iff :
    Runs δ h (Program.repeatFrom (state xs) (advance r it)) h' out ↔
      Traverse δ r it xs h h' out := by
  rw [repeat_iff]
  exact ⟨traverse_of_repeats,Traverse.repeats⟩

/-- Complete specification for a terminating evaluation, including
RequireObjectCoercible and acquisition of the synchronous iterator. -/
def Evaluation (δ : Dispatch) (r : Realm) (items : Value) (h h' : Heap)
    (out : Outcome Value) : Prop :=
  if items = .undefined ∨ items = .null then h' = h ∧ out = .error (.fault .typeError)
  else (∃ e, Runs δ h (getSyncIterator r items) h' (.error e) ∧ out = .error e) ∨
    ∃ mid it, Runs δ h (getSyncIterator r items) mid (.ok it) ∧ Traverse δ r it [] mid h' out

theorem sum_iff (items : Value) :
    Runs δ h (sumPrecise r items) h' out ↔ Evaluation δ r items h h' out := by
  unfold Evaluation
  split
  next nullish =>
    have fail : sumPrecise r items = .raise .typeError := by
      rcases nullish with rfl | rfl <;> rfl
    rw [fail]
    exact ⟨fun run => by cases run; exact ⟨rfl,rfl⟩,by rintro ⟨rfl,rfl⟩; exact .done⟩
  next ok =>
    have coercible : items.requireObjectCoercible = .ok () := by
      cases items <;> first | rfl | simp at ok
    rw [sumPrecise,coercible]
    change Runs δ h (Program.bind (getSyncIterator r items) fun it =>
      Program.repeatFrom (state []) (advance r it)) h' out ↔ _
    rw [question_iff,or_comm]
    simp only [loop_iff]

theorem method_iff (args : List Value) :
    Runs δ h (mathMethod r .sumPrecise args) h' out ↔
      Evaluation δ r (argument args 0) h h' out := sum_iff _

theorem builtin_iff (fn : ObjectId) (recv : Value) (args : List Value) :
    Runs δ h (builtinCall r fn (.math .sumPrecise) recv args) h' out ↔
      Evaluation δ r (argument args 0) h h' out := method_iff _

/-- Errors created by the summation loop already have an identity before
IteratorClose. The built-in exception wrapper preserves that identity. -/
theorem expose_thrown (fn : ObjectId) (recv : Value) (args : List Value)
    (ev : Evaluation δ r (argument args 0) h h' (.error (.thrown v))) :
    Runs δ h (exposeThrow r (builtinCall r fn (.math .sumPrecise) recv args))
      h' (.error (.thrown v)) :=
  Runs.expose_thrown r ((builtin_iff fn recv args).mpr ev)

/-- Number values actually obtained from the iterator, in order. -/
inductive Reads (δ : Dispatch) (r : Realm) (it : IteratorRecord) :
    Heap → List Number → Heap → Prop where
  | empty {start : Heap} : Reads δ r it start [] start
  | cons {start mid finish : Heap} {n : Number} {tail : List Number}
      (read : Runs δ start (readNext r it) mid (.ok (some (.number n))))
      (rest : Reads δ r it mid tail finish) :
      Reads δ r it start (n :: tail) finish

/-- Every normal result is obtained after exhaustion. No early return
is possible even after either infinity or a NaN. -/
theorem normal_trace (run : Traverse δ r it xs h h' out) (length : xs.length ≤ limit)
    (normal : out = .ok v) :
    ∃ mid ys n, Reads δ r it h ys mid ∧ Runs δ mid (readNext r it) h' (.ok none) ∧
      xs.length + ys.length ≤ limit ∧ v = .number n ∧ Correct (xs ++ ys) n := by
  induction run with
  | done read exact =>
    cases normal
    exact ⟨_,[],_,.empty,read,by simpa,rfl,by simpa⟩
  | failed | full | invalid => contradiction
  | @more start mid n xs finish out read room _ ih =>
    obtain ⟨last,ys,z,reads,done,bound,eq,result⟩ := ih (by simp; omega) normal
    simp only [List.length_append,List.length_singleton] at bound
    exact ⟨last,n::ys,z,.cons read reads,done,by simp; omega,eq,by simpa using result⟩

theorem of_reads {mid : Heap} {ys : List Number} (reads : Reads δ r it h ys mid)
    (done : Runs δ mid (readNext r it) h' (.ok none))
    (bound : xs.length + ys.length ≤ limit) (exact : Correct (xs ++ ys) n) :
    Traverse δ r it xs h h' (.ok (.number n)) := by
  induction reads generalizing xs with
  | empty => exact .done done (by simpa using exact)
  | cons read _ ih =>
    simp only [List.length_cons] at bound
    refine .more read (by omega) (ih done (by simp; omega) ?_)
    simpa using exact

theorem normal_iff (items : Value) (v : Value) :
    Runs δ h (sumPrecise r items) h' (.ok v) ↔
      items ≠ .undefined ∧ items ≠ .null ∧
      ∃ start it mid ys n,
        Runs δ h (getSyncIterator r items) start (.ok it) ∧
        Reads δ r it start ys mid ∧ Runs δ mid (readNext r it) h' (.ok none) ∧
        ys.length ≤ limit ∧ v = .number n ∧ Correct ys n := by
  rw [sum_iff,Evaluation]
  split
  next bad => rcases bad with rfl | rfl <;> simp
  next good =>
    constructor
    · rintro (⟨_,_,impossible⟩ | ⟨start,it,acquire,run⟩)
      · contradiction
      obtain ⟨mid,ys,n,values,done,bound,eq,exact⟩ := normal_trace run (Nat.zero_le _) rfl
      exact ⟨fun h => good (.inl h),fun h => good (.inr h),_,_,_,ys,n,
        acquire,values,done,by simpa using bound,eq,exact⟩
    · rintro ⟨_,_,start,it,mid,ys,n,acquire,values,done,bound,rfl,exact⟩
      exact .inr ⟨_,_,acquire,of_reads values done (by simpa) exact⟩

/-- Actual [[Call]] of the installed built-in uses the target realm's
iterator symbol and error prototypes and restores the caller's context. -/
theorem call_body (caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (stack : ContextStack) (fn : ObjectId) (cell : Cell)
    (tag : cell.flavor = .builtin (.math .sumPrecise)) (realm : cell.realm = some r)
    (recv : Value) (args : List Value) :
    (ecmaDispatch caller opts host policy).body stack fn cell (.call recv args) =
      some (withContext {realm := r,function := some fn}
        (exposeThrow r (sumPrecise r (argument args 0)))) := by
  simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,realm,Option.map_some]
  rfl

theorem invoke_body (caller : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (fn : ObjectId) (cell : Cell)
    (found : h.objects fn = some cell) (tag : cell.flavor = .builtin (.math .sumPrecise))
    (realm : cell.realm = some r) (recv : Value) (args : List Value)
    (run : Runs (ecmaDispatch caller opts host policy)
      {h with contexts := {realm := r,function := some fn} :: h.contexts}
      (exposeThrow r (sumPrecise r (argument args 0))) h' out) :
    Runs (ecmaDispatch caller opts host policy) h (invoke fn (.call recv args))
      {h' with contexts := h.contexts} out := by
  refine .step (.invoke found (call_body caller opts host policy _ fn cell tag realm recv args)
    (withContext_restores _ _ _ _ _ _ run)) .done

end Ecma262.Runtime.SumProof
