module

public import Ecma262.Runtime.RegExpMatchAllAudit.Creation
public import Ecma262.Runtime.EnumerationAudit.Results
public import Ecma262.Runtime.ArrayPublic
public import Ecma262.Runtime.PromiseAudit.Intrinsic

@[expose] public section

namespace Ecma262.Runtime.RegExpMatchAllAudit
open ReferenceRecords RegExpReplaceAudit OperatorsAudit
open Enumeration (publish hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000

variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy}
    {h f : Heap} {recv v : Value} {done : Bool}
    {obj : ObjectId} {c : Cell} {it : RegExpIterator} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def emit (r : Realm) (v : Value) (done : Bool) : Effect Value := fun h f out =>
  ∃ id, h.objects id = none ∧ f = publish r h id v done ∧ out = .ok (.object id)

theorem emit_iff (ordinary : Enumeration.ResultMethods δ) :
    followed (run δ (createIterResultObject r v done)) (fun o => success (Value.object o)) =
      emit r v done := by
  funext h f out
  apply propext
  simp only [followed,run,Enumeration.create_iff ordinary,success,emit]
  constructor
  · rintro (⟨_,_,⟨_,free,rfl,eq⟩,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨_,free,rfl,rfl⟩
  · rintro ⟨id,free,rfl,rfl⟩
    exact .inl ⟨_,id,⟨_,free,rfl,rfl⟩,rfl,rfl⟩

def finish (c : Cell) (it : RegExpIterator) : Cell :=
  {c with regExpIterator := some {it with done := true}}

/-- Re-read the cell after RegExpExec. A callback may have changed
ordinary properties, the prototype or extensibility. -/
def mark (obj : ObjectId) (it : RegExpIterator) : Effect Unit :=
  followed (objectSlot obj) fun latest => writeSlot obj (finish latest it)

theorem mark_iff {out : Outcome Unit} :
    mark obj it h f out ↔ ∃ latest, h.objects obj = some latest ∧
      f = h.set obj (finish latest it) ∧ out = .ok () := by
  constructor
  · rintro (⟨_,_,⟨_,found,rfl,eq⟩,_,rfl,rfl⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨_,found,rfl,rfl⟩
  · rintro ⟨_,found,rfl,rfl⟩
    exact .inl ⟨_,_,⟨_,found,rfl,rfl⟩,⟨_,found⟩,rfl,rfl⟩

def observeMatch (δ : Dispatch) (r : Realm) (it : RegExpIterator) (m : ObjectId) : Effect Unit :=
  followed (matchText δ r m) (advanceIfEmpty δ r it.matcher it.string it.fullUnicode)

def branch (δ : Dispatch) (r : Realm) (obj : ObjectId) (it : RegExpIterator) :
    Option ObjectId → Effect Value
  | none => followed (mark obj it) fun _ => emit r .undefined true
  | some m =>
    if it.global then followed (observeMatch δ r it m) fun _ => emit r (.object m) false
    else followed (mark obj it) fun _ => emit r (.object m) false

def step (δ : Dispatch) (r : Realm) (obj : ObjectId) (it : RegExpIterator) : Effect Value :=
  if it.done then emit r .undefined true
  else followed (execute δ r it.matcher it.string) (branch δ r obj it)

def next (δ : Dispatch) (r : Realm) (recv : Value) : Effect Value :=
  match recv with
  | .object obj => followed (objectSlot obj) fun c =>
    match c.regExpIterator with
    | some it => step δ r obj it
    | none => ReferenceRecords.failure .typeError
  | _ => ReferenceRecords.failure .typeError

theorem run_next (ordinary : Enumeration.ResultMethods δ) :
    run δ (regExpIteratorNext r recv) = next δ r recv := by
  cases recv <;> simp only [regExpIteratorNext,requireObject,next,Bind.bind,pure,run_raise,
    run_bind,followed_failure,followed_success,run_done,run_read]
  apply congrArg (followed _)
  funext cell
  cases cell.regExpIterator with
  | none => exact run_raise _
  | some active =>
    cases live : active.done
    · simp only [step,live,Bool.false_eq_true,ite_false,run_bind,run_execute]
      apply congrArg (followed _)
      funext matched
      cases matched <;> cases global : active.global <;>
        simp only [global,branch,mark,finish,observeMatch,Bool.false_eq_true,ite_false,ite_true,
          Option.isNone,Option.map,Option.getD,Bool.not_true,Bool.not_false,Bool.false_or,
          Bool.true_or,run_bind,run_done,run_matchText,run_advance,run_read,
          ReferenceRecords.run_write,emit_iff ordinary,CallAudit.followed_assoc]
    · simp only [step,live,ite_true,run_bind,run_done,emit_iff ordinary]

theorem on_cell (ordinary : Enumeration.ResultMethods δ) (found : h.objects obj = some c) :
    Runs δ h (regExpIteratorNext r (.object obj)) f out ↔
      (match c.regExpIterator with
      | some it => step δ r obj it
      | none => ReferenceRecords.failure .typeError) h f out := by
  rw [←run,run_next ordinary,next]
  constructor
  · rintro (⟨_,_,⟨_,seen,rfl,eq⟩,body⟩|⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    cases found.symm.trans seen
    exact body
  · exact fun p => .inl ⟨_,_,⟨_,found,rfl,rfl⟩,p⟩

theorem live (found : h.objects obj = some c) (slot : c.regExpIterator = some it) :
    Runs dispatch h (regExpIteratorNext r (.object obj)) f out ↔
      step dispatch r obj it h f out := by
  rw [on_cell (fun _ _ _ _ _ => rfl) found,slot]

end Ecma262.Runtime.RegExpMatchAllAudit
