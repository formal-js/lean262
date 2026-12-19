module

public import Ecma262.Runtime.OperatorsAudit.Binary
public import Ecma262.Runtime.BufferGrowth.Public
public import Ecma262.Runtime.BufferGrowth.Interference

@[expose] public section

namespace Ecma262.Runtime.BufferGrowth
open ReferenceRecords
open WeakConstructors (enter)
open BufferPublic (Link publicCall receiver)
open BufferConstructors (Record)
open Sharing Sharing.Grow
open Memory (Bytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h startHeap mid base final : Heap} {δ : Dispatch} {args : List Value}
  {o fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg : Value} {access : SharedAccess}
  {c : Cell} {i len n cap size k : Nat} {b : BufferSlots} {msg : Payload} {req : Request}
local notation "dispatch" => ecmaDispatch initial opts host policy

open BigIntAudit.Width (index index_steps)
open CollectionAbrupt (Published)
variable {e reason : Abrupt}

/-- The max slot is required even when the length argument would
throw. A missing object identity makes the underlying Read unavailable
(whereas an allocated object of the wrong kind raises TypeError). -/
def check (h : Heap) : Value → Option (Except Fault ObjectId)
  | .object o => (h.objects o).map fun c =>
    match c.buffer with
    | some b => if b.maxByteLength.isSome && b.isShared then .ok o else .error .typeError
    | none => .error .typeError
  | _ => some (.error .typeError)

theorem steps :
    effect δ r recv arg h final out ↔
    match check h recv with
    | none => False
    | some (.error f) => final = h ∧ out = .error (.fault f)
    | some (.ok obj) => followed (index δ r arg) (choice δ obj) h final out := by
  cases recv <;> try
    simp only [effect,BufferPublic.receiver,ArgumentAudit.expectObject,followed_failure,check]; rfl
  rename_i obj
  cases found : h.objects obj with
  | none =>
    simp only [effect,BufferPublic.receiver,ArgumentAudit.expectObject,followed_success,
      OperatorsAudit.followed_assoc]
    simp [check,found,followed,objectSlot]
  | some cell =>
    have read : ∀ f (res : Outcome Cell), objectSlot obj h f res ↔ f = h ∧ res = .ok cell := by
      intro f res; simp [objectSlot,found]
    rw [effect,BufferPublic.receiver,ArgumentAudit.expectObject,followed_success,
      OperatorsAudit.followed_assoc]
    have atCell {k : Cell → Effect Value} :
        followed (objectSlot obj) k h final out ↔ k cell h final out := by
      simp [followed,read]
      constructor
      · rintro ⟨_,_,⟨rfl,rfl⟩,go⟩; exact go
      · intro go; exact ⟨_,_,⟨rfl,rfl⟩,go⟩
    rw [atCell,check,found]
    cases slot : cell.buffer with
    | none => simp only [Option.map_some,slot,followed_failure]; rfl
    | some b =>
      cases sh : b.isShared <;> cases maximum : b.maxByteLength <;>
        simp only [Option.map_some,slot,sh,maximum,Option.isSome_none,Option.isSome_some,
          Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_true,ite_false,beq_self_eq_true,
          beq_iff_eq,followed_success,followed_failure,argumentStep] <;> rfl

theorem effect_ok :
    effect δ r recv arg h final (.ok v) ↔
      ∃ obj mid n, check h recv = some (.ok obj) ∧ index δ r arg h mid (.ok n) ∧
        n < 2^53 ∧ choice δ obj n mid final (.ok v) := by
  rw [steps]
  cases check h recv with
  | none => simp
  | some answer =>
    cases answer with
    | error => simp
    | ok obj =>
      simp only [followed_ok,Option.some.injEq,Except.ok.injEq]
      constructor
      · rintro ⟨_,_,ok,tail⟩; exact ⟨_,_,_,rfl,ok,index_bound ok,tail⟩
      · rintro ⟨_,_,_,rfl,ok,_,tail⟩; exact ⟨_,_,ok,tail⟩

theorem effect_err :
    effect δ r recv arg h final (.error e) ↔
      (check h recv = some (.error .typeError) ∧ final = h ∧ e = .fault .typeError) ∨
      ∃ obj, check h recv = some (.ok obj) ∧
      (index δ r arg h final (.error e) ∨ ∃ mid n, index δ r arg h mid (.ok n) ∧
        n < 2^53 ∧ choice δ obj n mid final (.error e)) := by
  have fault : ∀ f, check h recv = some (.error f) → f = .typeError := by
    intro f bad
    cases recv <;> simp [check] at bad
    all_goals first | exact bad.symm | skip
    obtain ⟨_,_,eq⟩ := bad
    split at eq
    · split at eq <;> cases eq; rfl
    · cases eq; rfl
  rw [steps]
  cases hcheck : check h recv with
  | none => simp
  | some answer =>
    cases answer with
    | error f => cases fault f hcheck; simp
    | ok obj =>
      simp only [followed_error,Option.some.injEq,Except.ok.injEq,reduceCtorEq,false_and,false_or]
      constructor
      · rintro (bad|⟨_,_,ok,tail⟩)
        · exact ⟨_,rfl,.inl bad⟩
        · exact ⟨_,rfl,.inr ⟨_,_,ok,index_bound ok,tail⟩⟩
      · rintro ⟨_,rfl,bad|⟨_,_,ok,_,tail⟩⟩
        · exact .inl bad
        · exact .inr ⟨_,_,ok,tail⟩

theorem observed_ok (ins : Record r h true access)
    (link : Link r h true (lit "grow") 1 .grow fn) :
    Runs dispatch h (publicCall r true (lit "grow") recv args) final (.ok v) ↔
      v = .undefined ∧ ∃ obj mid n stop, check h recv = some (.ok obj) ∧
        index dispatch r (argument args 0) (enter h r fn) mid (.ok n) ∧ n < 2^53 ∧
        choice dispatch obj n mid stop (.ok .undefined) ∧ final = {stop with contexts := h.contexts} := by
  have eq : check (enter h r fn) recv = check h recv := by cases recv <;> rfl
  rw [public_iff ins link,ArrayPublic.observe]
  simp only [effect_ok,eq]
  constructor
  · rintro ⟨_,⟨_,_,_,checkOk,argOk,small,go⟩,back⟩
    cases (choice_ok.mp go).1
    exact ⟨rfl,_,_,_,_,checkOk,argOk,small,go,back⟩
  · rintro ⟨rfl,_,_,_,_,checkOk,argOk,small,go,back⟩
    exact ⟨_,⟨_,_,_,checkOk,argOk,small,go⟩,back⟩

theorem observed_error (ins : Record r h true access)
    (link : Link r h true (lit "grow") 1 .grow fn) :
    Runs dispatch h (publicCall r true (lit "grow") recv args) final (.error e) ↔
      ∃ mid last reason, effect dispatch r recv (argument args 0) (enter h r fn) mid (.error reason) ∧
        Published r mid reason last e ∧ final = {last with contexts := h.contexts} :=
  public_iff ins link

theorem default_choice (unhandled : δ.host.growBuffer o n = .done false) :
    choice δ o n = standard δ o n := by
  have only : hook δ o n = success false := by
    funext h f res
    rw [← run_hook,run,BufferHook.default_grow unhandled]; rfl
  rw [choice,only,followed_success]
  rfl

theorem number (safe : n < 2^53) :
    index δ r (.number (.ofInt n)) = success n := by
  rw [← index_steps,index_number _ safe]
  exact run_done _

end Ecma262.Runtime.BufferGrowth
