module

public import Ecma262.Runtime.SymbolAudit.Installation
public import Ecma262.Runtime.WeakConstructors.Dispatch
public import Ecma262.Runtime.CollectionAbruptBase
public import Ecma262.Runtime.BufferConstructors.Creation

@[expose] public section

namespace Ecma262.Runtime.SymbolAudit
open WeakConstructors (enter wrap)
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {r caller : Realm} {h f : Heap} {fn o : ObjectId} {op : Op}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv v : Value} {s : SymbolId} {δ : Dispatch}

def action (r : Realm) (recv : Value) (args : List Value) : Op → Program Value
  | .intern => symbolFor r (argument args 0)
  | .keyFor => symbolKeyFor (argument args 0)
  | .description => symbolDescription recv
  | .string => symbolToString recv
  | .valueOf | .primitive => do return .symbol (← thisSymbolValue recv)

theorem At.dispatch (live : At r h op fn) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out ↔
      Runs (ecmaDispatch caller opts host policy) h (wrap r fn (action r recv args op)) f out := by
  rw [live.2.call_iff]
  cases op <;> rfl

theorem At.ok (live : At r h op fn) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f (.ok v) ↔
      ∃ m, Runs (ecmaDispatch caller opts host policy) (enter h r fn) (action r recv args op) m (.ok v) ∧
        f = {m with contexts := h.contexts} := by
  rw [live.dispatch,wrap,GlobalAudit.restored]
  simp only [BufferConstructors.exposed_ok]
  rfl

theorem At.abrupt (live : At r h op fn) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f (.error e) ↔
      ∃ m after raw, Runs (ecmaDispatch caller opts host policy) (enter h r fn) (action r recv args op) m (.error raw) ∧
        CollectionAbrupt.Published r m raw after e ∧ f = {after with contexts := h.contexts} := by
  rw [live.dispatch,wrap,GlobalAudit.restored]
  constructor
  · rintro ⟨_,a,back⟩
    obtain ⟨_,_,raw,pub⟩ := CollectionAbrupt.expose_error.mp a
    exact ⟨_,_,_,raw,pub,back⟩
  · rintro ⟨_,_,_,raw,pub,back⟩
    exact ⟨_,CollectionAbrupt.expose_error.mpr ⟨_,_,raw,pub⟩,back⟩

theorem At.normal (live : At r h op fn)
    (run : Runs (ecmaDispatch caller opts host policy) (enter h r fn)
      (action r recv args op) (enter h r fn) (.ok v)) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) h (.ok v) :=
  live.ok.mpr ⟨_,run,rfl⟩

theorem At.typeError (live : At r h op fn)
    (run : Runs (ecmaDispatch caller opts host policy) (enter h r fn)
      (action r recv args op) (enter h r fn) (.error (.fault .typeError)))
    (free : h.objects o = none) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) :=
  live.abrupt.mpr ⟨_,_,_,run,⟨o,free,rfl,rfl⟩,rfl⟩

theorem At.later (live : At r h op fn) (same : f.objects = h.objects) : At r f op fn := by
  refine ⟨?_,live.2.after (congrFun same _)⟩
  simp only [own,same]
  exact live.1

/-- Both the constructor object and its ordinary prototype perform a
direct lookup for these data methods. The accessor is handled separately. -/
theorem At.get (live : At r h op fn) (installed : Installed r h) (data : op ≠ .description) :
    Runs (ecmaDispatch caller opts host policy) h
      (Runtime.get (op.target r) (op.property r)) h (.ok (.object fn)) := by
  have targetCell : ∃ c, h.objects (op.target r) = some c ∧
      (c.flavor = .builtin .symbolCtor ∨ c.flavor = .ordinary ∧ c.typedArray = none) := by
    obtain ⟨ctor,found,_,flavor,_⟩ := installed.ctor.present
    obtain ⟨proto,seen,kind,untyped,_⟩ := installed.prototype
    cases op <;> first | exact ⟨ctor,found,.inl flavor⟩ | exact ⟨proto,seen,.inr ⟨kind,untyped⟩⟩
  obtain ⟨c,found,method⟩ := targetCell
  have prop := live.1
  simp only [own,found,Option.bind] at prop
  refine .step (.invoke found (body := ordinaryGet (op.target r) (op.property r)
    (.object (op.target r))) ?_ ?_) .done
  · rcases method with built|⟨plain,untyped⟩
    · simp [ecmaDispatch,runtimeDispatch,built,builtinBody,ordinaryBody]
    · simp [ecmaDispatch,runtimeDispatch,objectDispatch,plain,untyped,ordinaryBody]
  · refine .step (.invoke found (body := .done (some (op.descriptor fn))) ?_ .done) ?_
    · rcases method with built|⟨plain,untyped⟩
      · simp [ecmaDispatch,runtimeDispatch,built,builtinBody,ordinaryBody,prop]
      · simp [ecmaDispatch,runtimeDispatch,objectDispatch,plain,untyped,ordinaryBody,prop]
    · cases op <;> first | exact .done | contradiction

end Ecma262.Runtime.SymbolAudit
