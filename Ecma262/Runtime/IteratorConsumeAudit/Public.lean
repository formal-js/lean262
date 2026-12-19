module

public import Ecma262.Runtime.IteratorConsumeAudit.Array
public import Ecma262.Runtime.IteratorConsumeAudit.Render
public import Ecma262.Runtime.IteratorTransformAudit.Creation

@[expose] public section

namespace Ecma262.Runtime.IteratorConsumeAudit
open ReferenceRecords
open IteratorConstructors (Installed Linked catalog named)
open IteratorTransformAudit (publicCall observed)
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

inductive Op where
  | includes
  | join
  | toArray

def Op.name : Op → JSString
  | .includes => lit "includes"
  | .join => lit "join"
  | .toArray => lit "toArray"

def Op.code : Op → IteratorEagerMethod
  | .includes => .includes
  | .join => .join
  | .toArray => .toArray

def Op.length : Op → Nat
  | .includes | .join => 1
  | .toArray => 0

def Op.member (op : Op) := named .iterator op.name op.length (.eager op.code)

def algorithm (δ : Dispatch) (r : Realm) (op : Op) (recv : Value) (args : List Value) : Effect Value :=
  match op with
  | .includes => includes δ r recv (argument args 0) (argument args 1)
  | .join => join δ r recv (argument args 0)
  | .toArray => toArray δ r recv

variable {δ : Dispatch} {r initial : Realm} {h final : Heap} {fn : ObjectId}
  {args : List Value} {recv : Value} {op : Op} {opts : ScriptSyntax.Options}
  {host : Host} {policy : Option Sort.Policy} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem listed (op : Op) (r : Realm) : op.member ∈ catalog r := by
  cases op <;> simp [Op.member,Op.code,Op.length,Op.name,catalog]

theorem run_algorithm (op : Op) :
    run dispatch (iteratorEager r op.code recv args) = algorithm dispatch r op recv args := by
  cases op
  · exact run_includes
  · exact run_join
  · exact run_array (TemplateAudit.ecma initial opts host policy)

abbrev MethodAt (r : Realm) (h : Heap) (fn : ObjectId) (op : Op) :=
  Entry r h fn (.iteratorEager op.code) op.name op.length false

theorem call_iff (entry : MethodAt r h fn op) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
    ArrayPublic.observe r fn (algorithm dispatch r op recv args) h final out := by
  rw [entry.call_iff,wrap,GlobalAudit.restored,←run_algorithm]
  change (∃ bodyFinal, Runs dispatch (enter h r fn)
    (exposeThrow r (iteratorEager r op.code recv args)) bodyFinal out ∧
    final = {bodyFinal with contexts := h.contexts}) ↔ _
  cases out with
  | ok v => simp only [BufferConstructors.exposed_ok,ArrayPublic.observe,run]
  | error e =>
    simp only [CollectionAbrupt.expose_error,ArrayPublic.observe,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem public_iff (live : Installed r h) (link : Linked r h op.member fn) :
    Runs dispatch h (publicCall r op.member recv args) final out ↔
    ArrayPublic.observe r fn (algorithm dispatch r op recv args) h final out :=
  observed live link (run_algorithm op)

theorem installed (live : Installed r h) (op : Op) :
    ∃ fn, MethodAt r h fn op ∧ ∀ (recv : Value) args final out,
      Runs dispatch h (publicCall r op.member recv args) final out ↔
      ArrayPublic.observe r fn (algorithm dispatch r op recv args) h final out := by
  obtain ⟨fn,link⟩ := live.methods _ (listed op r)
  exact ⟨fn,link.entry,fun _ _ _ _ => public_iff live link⟩

end Ecma262.Runtime.IteratorConsumeAudit
