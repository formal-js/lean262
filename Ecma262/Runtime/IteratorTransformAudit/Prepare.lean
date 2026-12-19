module

public import Ecma262.Runtime.IteratorTransformAudit.Creation
public import Ecma262.Runtime.ForOfAudit.Head

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.IteratorTransformAudit
open ReferenceRecords
open ArrayFrom (guarded guarded_error guarded_ok)
open ObjectGrouping (run_guard)
open ArgumentAudit (expectObject run_object_required syncMethod run_syncMethod followed_assoc)
open ForOfAudit (fromObject run_direct)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {δ : Dispatch} {args : List Value} {recv fn : Value}
    {obj : ObjectId} {it : IteratorRecord} {h final : Heap}

inductive Transform where
  | map | filter | flatMap

def Transform.op : Transform → IteratorLazyMethod
  | .map => .map
  | .filter => .filter
  | .flatMap => .flatMap

def start (it : IteratorRecord) (fn : Value) : Transform → LazyState
  | .map => .map it fn none
  | .filter => .filter it fn none
  | .flatMap => .flatMap it fn .zero none

def check (fn : Value) : Effect Unit :=
  followed (slot Cell.callable fn) fun ok =>
    if ok then success () else failure .typeError

theorem run_check :
    run δ (LazyFn.checkedCallback fn) = check fn := by
  simp only [LazyFn.checkedCallback,Bind.bind,run_bind,run_callable,check]
  apply congrArg (followed _)
  funext b
  cases b
  · exact run_raise _
  · exact run_done _

/-- Invalid callbacks close the receiver before a lookup of next could
run. The lookup itself is not guarded. No call to next is made here. -/
def prepare (δ : Dispatch) (r : Realm) (op : Transform) (recv fn : Value) : Effect LazyState :=
  followed (expectObject recv) fun o =>
  followed (guarded δ r ⟨o,.undefined,false⟩ (check fn)) fun _ =>
  followed (fromObject δ o) fun it => success (start it fn op)

theorem run_prepare (op : Transform) :
    run δ (LazyFn.prepare r op.op recv args) =
      prepare δ r op recv (argument args 0) := by
  cases op <;>
    simp [LazyFn.prepare,Transform.op,prepare,start,Bind.bind,pure,run_bind,run_object_required,
      run_done,run_guard,run_check,run_direct,followed_assoc,followed_success]

/-- Only the callable and the object are saved, not the result of opening
the iterable or even a reference to the property from which it was read. -/
def capture (δ : Dispatch) (r : Realm) (item : Value) : Effect LazyIterable :=
  followed (expectObject item) fun o =>
  followed (syncMethod δ r item) fun
    | none => failure .typeError
    | some method => success ⟨method,o⟩

theorem run_capture (item : Value) :
    run δ (LazyFn.captureIterable r item) = capture δ r item := by
  simp only [LazyFn.captureIterable,capture,Bind.bind,run_bind,run_object_required,run_syncMethod]
  apply congrArg (followed _)
  funext o
  apply congrArg (followed _)
  funext m
  cases m
  · exact run_raise _
  · exact run_done _

def captures (δ : Dispatch) (r : Realm) : List Value → Effect (List LazyIterable)
  | [] => success []
  | item :: rest => followed (capture δ r item) fun saved =>
    followed (captures δ r rest) fun others => success (saved :: others)

private theorem run_captures (args : List Value) (rev : List LazyIterable) :
    run δ (List.mapM.loop (LazyFn.captureIterable r) args rev) =
    followed (captures δ r args) (fun xs => success (rev.reverse ++ xs)) := by
  induction args generalizing rev with
  | nil => simp only [List.mapM.loop,pure,run_done,captures,followed_success,List.append_nil]
  | cons item rest ih =>
    rw [List.mapM.loop]
    simp only [Bind.bind,run_bind,run_capture,ih,captures,followed_assoc,followed_success,
      List.reverse_cons,List.append_assoc,List.singleton_append]

def concat (δ : Dispatch) (r : Realm) (args : List Value) : Effect LazyState :=
  followed (captures δ r args) fun pending => success (.concat pending none)

theorem run_concat :
    run δ (LazyFn.prepare r .concat recv args) = concat δ r args := by
  change run δ (Program.bind (args.mapM (LazyFn.captureIterable r))
    (fun saved => Program.done (LazyState.concat saved none))) = _
  simp only [List.mapM,run_bind,run_captures,run_done,List.reverse_nil,List.nil_append,
    followed_assoc,followed_success,concat]

/-- A successful capture pass preserves the order of the actual arguments.
Calls to open occur on resumption, so even a later invalid argument does
not require closing an earlier item. -/
theorem captured_order {saved : List LazyIterable}
    (ok : captures δ r args h final (.ok saved)) :
    saved.map (fun item => Value.object item.iterable) = args := by
  induction args generalizing h final saved with
  | nil =>
    obtain ⟨_,eq⟩ := ok
    cases eq; rfl
  | cons item rest ih =>
    obtain ⟨mid,s,first,tail⟩ := followed_ok.mp ok
    obtain ⟨_,other,got,_,eq⟩ := followed_ok.mp tail
    cases eq
    rw [List.map_cons,ih got]
    obtain ⟨_,o,expect,selected⟩ := followed_ok.mp first
    cases item <;> try cases expect.2
    obtain ⟨_,m,_,choice⟩ := followed_ok.mp selected
    cases m <;> cases choice.2
    rfl

end Ecma262.Runtime.IteratorTransformAudit
