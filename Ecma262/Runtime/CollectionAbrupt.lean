module

public import Ecma262.Runtime.CollectionAbruptHas
public import Ecma262.Runtime.CollectionAbruptEach
public import Ecma262.Runtime.GlobalAudit.Evaluation
public import Ecma262.Runtime.WeakConstructors.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
Abrupt executions of actual collection method calls. The raw failure
derivation ends at the effect which failed. The outer call materializes
internal faults in the owner realm and restores the caller's context stack,
retaining the heap left by the callback or cleanup. No assumptions on
callee behavior, receiver stability, or iterator length are imposed.
-/
namespace Ecma262.Runtime.CollectionAbrupt
open Collections CollectionKeys CollectionOrder WeakConstructors

inductive Operation
  | combine (op : SetOp)
  | setEach
  | mapEach

def Operation.code : Operation → Builtin
  | .combine op => .set (.combine op)
  | .setEach => .set .forEach
  | .mapEach => .map .forEach

/-- Retain both initial brand checks separately from callback errors.
The first may fail for a primitive receiver and the second for an object
without the required slot. -/
def Guard (δ : Dispatch) (recv : Value) (entries : ObjectId → Program α)
    (h f : Heap) (e : Abrupt) (rest : ObjectId → Heap → Prop) :=
  Runs δ h (requireObject recv) f (.error e) ∨
  ∃ m obj, Runs δ h (requireObject recv) m (.ok obj) ∧
    (Runs δ m (entries obj) f (.error e) ∨
      ∃ after xs, Runs δ m (entries obj) after (.ok xs) ∧ rest obj after)

def Raw (δ : Dispatch) (r : Realm) (op : Operation) (recv : Value) (args : List Value)
    (h f : Heap) (e : Abrupt) :=
  let a := argument args 0
  let b := argument args 1
  match op with
  | .combine method => Guard δ recv setEntries h f e fun obj after =>
      SetFailure δ r obj method a after f e
  | .setEach => Guard δ recv setEntries h f e fun obj after =>
      EachFailure ⟨δ,setEntries,fun k _ => k,obj,a,b⟩ after f e
  | .mapEach => Guard δ recv mapEntries h f e fun obj after =>
      EachFailure ⟨δ,mapEntries,fun _ v => v,obj,a,b⟩ after f e

variable {δ : Dispatch} {h f : Heap} {fn : ObjectId} {owner caller : Realm}
    {recv : Value} {args : List Value} {e : Abrupt} {op : Operation}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {c : Cell}

private theorem guard_iff {entries : ObjectId → Program α}
    {rest : ObjectId → Program Value} {test : ObjectId → Heap → Prop}
    (eq : ∀ {o m}, Runs δ m (rest o) f (.error e) ↔ test o m) :
    Runs δ h (Program.bind (requireObject recv) fun o =>
      Program.bind (entries o) fun _ => rest o) f (.error e) ↔
      Guard δ recv entries h f e test := by
  simp only [bind_error,Guard,eq]

theorem raw_iff :
    Runs δ h (builtinCall owner fn op.code recv args opts) f (.error e) ↔
    Raw δ owner op recv args h f e := by
  cases op with
  | combine method =>
    exact guard_iff (rest := fun obj => setCombine owner obj method (argument args 0))
      (entries := setEntries) (recv := recv)
      (test := fun obj m => SetFailure δ owner obj method (argument args 0) m f e) set_iff
  | setEach =>
    let p := fun obj => EachContext.mk δ setEntries (fun k _ => k) obj
      (argument args 0) (argument args 1)
    exact guard_iff (rest := fun obj => forEachEntry setEntries (fun k _ => k) obj
      (argument args 0) (argument args 1)) (entries := setEntries) (recv := recv)
      (test := fun obj m => EachFailure (p obj) m f e) (fun {o _} => each_iff (p := p o))
  | mapEach =>
    let p := fun obj => EachContext.mk δ mapEntries (fun _ v => v) obj
      (argument args 0) (argument args 1)
    exact guard_iff (rest := fun obj => forEachEntry mapEntries (fun _ v => v) obj
      (argument args 0) (argument args 1)) (entries := mapEntries) (recv := recv)
      (test := fun obj m => EachFailure (p obj) m f e) (fun {o _} => each_iff (p := p o))

def Observed (δ : Dispatch) (owner : Realm) (fn : ObjectId) (op : Operation)
    (recv : Value) (args : List Value) (h f : Heap) (e : Abrupt) :=
  ∃ after final raw,
    Raw δ owner op recv args (enter h owner fn) after raw ∧
      Published owner after raw final e ∧ f = {final with contexts := h.contexts}

theorem wrapped_iff :
    Runs δ h (wrap owner fn (builtinCall owner fn op.code recv args opts)) f (.error e) ↔
      Observed δ owner fn op recv args h f e := by
  rw [wrap,GlobalAudit.restored]
  constructor
  · rintro ⟨_,inside,back⟩
    obtain ⟨_,_,run,publish⟩ := expose_error.mp inside
    exact ⟨_,_,_,raw_iff.mp run,publish,back⟩
  · rintro ⟨_,_,_,raw,publish,back⟩
    exact ⟨_,expose_error.mpr ⟨_,_,raw_iff.mpr raw,publish⟩,back⟩

/-- Exact abrupt completion at the ecmaDispatch call boundary, including
borrowed methods and calls across realms. Method identity is determined
by the live cell, independently of its public name or length. -/
theorem call_iff (live : h.objects fn = some c) (realm : c.realm = some owner)
    (code : c.flavor = .builtin op.code) (callable : c.callable = true) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f (.error e) ↔
      Observed (ecmaDispatch caller opts host policy) owner fn op recv args h f e := by
  have selected : (ecmaDispatch caller opts host policy).body h.contexts fn c (.call recv args) =
      some (wrap owner fn (builtinCall owner fn op.code recv args opts)) := by
    simp only [ecmaDispatch,runtimeDispatch,code,builtinBody,realm,Option.map_some,wrap,active]
  rw [← wrapped_iff (opts := opts),← StringInstances.invoke_iff live selected]
  change Runs _ _ (Program.bind (read fn) (fun c =>
    if c.callable then invoke fn (.call recv args) else .raise .typeError)) _ _ ↔ _
  rw [Methods.read_at live,callable,ite_eq_left rfl]

end Ecma262.Runtime.CollectionAbrupt
