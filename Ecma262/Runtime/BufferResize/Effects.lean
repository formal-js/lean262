module

public import Ecma262.Runtime.BufferPublic
public import Ecma262.Runtime.BigIntAudit.Width
public import Ecma262.Runtime.DateAudit.Effects
public import Ecma262.Runtime.BufferConstructors.Resize

@[expose] public section

namespace Ecma262.Runtime.BufferResize
open ReferenceRecords
open BufferConstructors.Resize (checked fallback)
open DateAudit (extract run_extract)
open BigIntAudit.Width (index index_steps)
open CallAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The two entry checks, in specification order. No user code is
invoked until both have passed. In particular, attachment is not tested
at this point. -/
def gate (recv : Value) : Effect ObjectId :=
  followed (ArgumentAudit.expectObject recv) fun o =>
  followed (objectSlot o) fun c =>
  match c.buffer with
  | none => failure .typeError
  | some b => match b.maxByteLength with
    | none => failure .typeError
    | some _ => if b.isShared then failure .typeError else success o

def hook (δ : Dispatch) (o : ObjectId) (n : Nat) : Effect Bool := fun h f out =>
  Runs δ h (δ.host.resizeBuffer o n) f out ∧ BufferHook.Resize o n h f out

def resize (δ : Dispatch) (o : ObjectId) (n : Nat) : Effect Value :=
  followed (hook δ o n) fun handled =>
    if handled then success .undefined else run δ (fallback o n)

def available (h : Heap) (o : ObjectId) (b : BufferSlots) :=
  BufferHook.slots h o = some b

def live (o : ObjectId) : Effect BufferSlots := fun h f out =>
  ∃ b, available h o b ∧ f = h ∧ out = .ok b

def guard (δ : Dispatch) (o : ObjectId) (n : Nat) (b : BufferSlots) : Effect Value :=
  if b.detached then failure .typeError else
    followed (extract b.maxByteLength) fun cap =>
    if n > cap then failure .rangeError else resize δ o n

noncomputable def effect (δ : Dispatch) (r : Realm) (recv v : Value) : Effect Value :=
  followed (gate recv) fun o =>
  followed (index δ r v) fun n =>
  followed (live o) (guard δ o n)

variable {δ : Dispatch} {o : ObjectId} {r caller : Realm} {v recv : Value}
  {h m f : Heap} {n cap : Nat} {b : BufferSlots} {c : Cell}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {access : SharedAccess}
local notation "dispatch" => ecmaDispatch caller opts host policy

theorem run_live : run δ (bufferSlots o) = live o := by
  simp only [bufferSlots,Bind.bind,run_bind,run_read,run_extract]
  funext h f out
  apply propext
  simp [live,available,BufferHook.slots,followed,objectSlot,extract,Option.bind_eq_some_iff]
  grind

theorem run_hook : run δ (hostResizeArrayBuffer o n) = hook δ o n := by
  funext h f out
  exact propext BufferHook.resize_iff

theorem run_checked :
    run δ (checked o n) = followed (live o) (guard δ o n) := by
  simp only [checked,Bind.bind,run_bind,run_live]
  congr 1
  funext src
  unfold guard
  split
  · exact run_raise _
  rw [run_bind,run_extract]
  congr 1
  funext cap
  split
  · exact run_raise _
  rw [run_bind,run_hook,resize]
  congr 1
  funext handled
  cases handled
  · rfl
  · exact run_done _

theorem gate_eq :
    followed (BufferPublic.receiver recv false) (fun p =>
      match p.2.maxByteLength with
      | none => failure .typeError
      | some _ => success p.1) = gate recv := by
  simp only [BufferPublic.receiver,gate,followed_assoc]
  congr 1
  funext obj
  congr 1
  funext cell
  cases eq : cell.buffer with
  | none => exact followed_failure _ _
  | some slots =>
    cases kind : slots.isShared <;> cases cap : slots.maxByteLength <;>
      simp [cap,kind,followed_success,followed_failure]

theorem algorithm :
    run δ (resizeArrayBuffer r recv v) = effect δ r recv v := by
  unfold resizeArrayBuffer
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,run_bind,
    BufferPublic.run_receiver,effect,←gate_eq,followed_assoc]
  congr 1
  funext p
  obtain ⟨o,b⟩ := p
  cases cap : b.maxByteLength <;> simp only [cap,followed_success,followed_failure]
  · exact run_raise _
  · change run δ (Program.bind (interpret (toIndex r.options v)) (checked o)) = _
    rw [run_bind,index_steps]
    congr 1
    funext n
    exact run_checked

theorem installed (ins : BufferConstructors.Record r h false access) (recv : Value)
    (args : List Value) :
    ∃ fn, BufferPublic.Link r h false (lit "resize") 1 .resize fn ∧
      ∀ last out, Runs dispatch h (BufferPublic.publicCall r false (lit "resize") recv args)
        last out ↔ ArrayPublic.observe r fn
          (effect dispatch r recv (argument args 0)) h last out :=
  BufferPublic.all_methods ins (by decide +kernel) algorithm

end Ecma262.Runtime.BufferResize
