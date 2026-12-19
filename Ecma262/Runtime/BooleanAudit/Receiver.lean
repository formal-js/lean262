module

public import Ecma262.Runtime.BooleanAudit.Installation
public import Ecma262.Runtime.WeakConstructors.Dispatch
public import Ecma262.Runtime.FundamentalConstructors.Primitive
public import Ecma262.Runtime.ProxyAudit.Revocation

@[expose] public section

namespace Ecma262.Runtime.BooleanAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r initial : Realm} {h mid final : Heap} {o p fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value} {b : Bool}
local notation "dispatch" => ecmaDispatch initial opts host policy

open ReferenceRecords (run run_read objectSlot run_bind run_raise run_done followed failure success)
variable {op : Op}

def Op.result (op : Op) (b : Bool) : Value :=
  match op with
  | .valueOf => .boolean b
  | .toString => .string (if b then lit "true" else lit "false")

def data : Option Box → Option Bool
  | some (.boolean b) => some b
  | _ => none

/-- The outer option represents a missing heap entry, for which reading
the internal slots has no run. A present but unbranded receiver has the
inner value none, corresponding to TypeError. No prototype is consulted. -/
def receiver (h : Heap) : Value → Option (Option Bool)
  | .boolean b => some (some b)
  | .object o => (h.objects o).map fun c => data c.primitive
  | _ => some none

def outcome (f : Bool → α) : Option Bool → Outcome α
  | some b => .ok (f b)
  | none => .error (.fault .typeError)

theorem extract :
    Runs δ h (thisBooleanValue recv) final out ↔
    final = h ∧ (receiver h recv).map (outcome id) = some out := by
  cases recv with
  | object o =>
    change run _ _ _ _ _ ↔ _
    simp only [thisBooleanValue,receiver,Bind.bind,pure,run_bind,run_read,followed,
      objectSlot,reduceCtorEq,and_false,false_and,exists_false,or_false]
    cases live : h.objects o with
    | none => simp
    | some c =>
      simp [and_assoc]
      rcases c.primitive with _|(_|_|_|_) <;>
        simp [run_raise,run_done,ReferenceRecords.failure,success,data,outcome,eq_comm]
  | _ =>
    change run _ _ _ _ _ ↔ _
    simp [thisBooleanValue,pure,receiver,run_raise,run_done,ReferenceRecords.failure,success,outcome,eq_comm]

theorem body (op : Op) :
    builtinCall r fn op.code recv args opts =
    Program.bind (thisBooleanValue recv) (fun b => .done (op.result b)) := by
  cases op <;> rfl

theorem raw :
    Runs δ h (builtinCall r fn op.code recv args opts) final out ↔
    final = h ∧ (receiver h recv).map (outcome op.result) = some out := by
  rw [body,Conventions.question_iff]
  simp only [extract]
  rcases receiver h recv with _|(_|b) <;> simp [outcome,and_assoc,eq_comm]
  rw [eq_comm (a := h)]
  exact ArrayInstances.done_iff

theorem object (live : h.objects o = some c) :
    receiver h (.object o) = some (data c.primitive) := by simp [receiver,live]

theorem branded (live : h.objects o = some c) (brand : c.primitive = some (.boolean b)) :
    receiver h (.object o) = some (some b) := by rw [object live,brand]; rfl

theorem entered (recv : Value) : receiver (enter h r fn) recv = receiver h recv := by
  cases recv <;> rfl

end Ecma262.Runtime.BooleanAudit
