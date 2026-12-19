module

public import Ecma262.Runtime.BooleanAudit.Receiver
public import Ecma262.Runtime.ArrayPublic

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

variable {op : Op}

def publicCall (r : Realm) (op : Op) (recv : Value) (args : List Value := []) :
    Program Value := do
  call (← get r.booleanProto (.str op.name)) recv args

theorem lookup (ins : Installed r h) (link : Link r h op fn) :
    TemplateAudit.Exact dispatch h (get r.booleanProto (.str op.name)) h (.object fn) := by
  obtain ⟨c,found,ord,typed,_⟩ := ins.prototype
  have ownFn := link.1
  simp only [own,found,Option.bind_some,Attributes.data] at ownFn
  apply ProxyAudit.exact_data found _ ownFn
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,ord,typed,ordinaryBody]

def withError (r : Realm) (h : Heap) (err : ObjectId) :=
  h.set err (errorCell (r.errorProto (.native .typeError)))

def observed (r : Realm) (h : Heap) (op : Op) (recv : Value) (final : Heap)
    (out : Outcome Value) : Prop :=
  match receiver h recv with
  | none => False
  | some (some b) => final = h ∧ out = .ok (op.result b)
  | some none => ∃ err, h.objects err = none ∧ final = withError r h err ∧
      out = .error (.thrown (.object err))

/-- The function's realm determines which TypeError is allocated. The
receiver needs no relationship to this realm, its prototypes or caller. -/
theorem borrowed_iff (entry : Entry r h fn op.code op.name 0 false) :
    Runs dispatch h (call (.object fn) recv args) final out ↔ observed r h op recv final out := by
  rw [entry.call_iff,wrap,GlobalAudit.restored]
  have first := entered (h := h) (r := r) (fn := fn) recv
  unfold enter at first
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,raw,first,observed]
    rcases receiver h recv with _|(_|b)
    · simp
    · simp [outcome]
    · constructor
      · rintro ⟨last,⟨rfl,eq⟩,rfl⟩
        cases eq
        exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,eq⟩
        cases eq
        exact ⟨_,⟨rfl,rfl⟩,rfl⟩
  | error e =>
    simp only [CollectionAbrupt.expose_error,raw,first,observed]
    rcases receiver h recv with _|(_|b)
    · simp
    · constructor
      · rintro ⟨last,⟨m,reason,⟨rfl,eq⟩,publication⟩,rfl⟩
        cases eq
        obtain ⟨err,free,rfl,rfl⟩ := publication
        exact ⟨err,free,rfl,rfl⟩
      · rintro ⟨err,free,rfl,eq⟩
        cases eq
        exact ⟨withError r (enter h r fn) err,⟨_,.fault .typeError,⟨rfl,rfl⟩,
          ⟨err,free,rfl,rfl⟩⟩,rfl⟩
    · simp [outcome]

theorem public_iff (ins : Installed r h) :
    Runs dispatch h (publicCall r op recv args) final out ↔ observed r h op recv final out := by
  obtain ⟨fn,link⟩ := ins.methods op
  change Runs _ _ (Program.bind (get _ _) fun f => call f recv args) _ _ ↔ _
  rw [ProxyAudit.exact_bind (lookup ins link),borrowed_iff link.2.1]

theorem success (ins : Installed r h) (valid : receiver h recv = some (some b)) :
    Runs dispatch h (publicCall r op recv args) h (.ok (op.result b)) := by
  rw [public_iff ins,observed,valid]
  exact ⟨rfl,rfl⟩

theorem rejection (ins : Installed r h) (invalid : receiver h recv = some none)
    (free : h.objects err = none) :
    Runs dispatch h (publicCall r op recv args) (withError r h err)
      (.error (.thrown (.object err))) := by
  rw [public_iff ins,observed,invalid]
  exact ⟨err,free,rfl,rfl⟩

end Ecma262.Runtime.BooleanAudit
