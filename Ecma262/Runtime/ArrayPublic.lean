module

public import Ecma262.Runtime.Flatten.Installation
public import Ecma262.Runtime.BufferConstructors.Creation
public import Ecma262.Runtime.CollectionAbruptBase
public import Ecma262.Runtime.GlobalAudit.Evaluation

@[expose] public section

namespace Ecma262.Runtime.ArrayPublic
open ReferenceRecords Flatten StandardConstructors.Generic
open WeakConstructors (enter wrap)
open CollectionAbrupt (Published expose_error)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r initial : Realm} {h final : Heap} {code : Builtin} {op : ArrayMethod}
  {fn : ObjectId} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv : Value} {args : List Value} {name : JSString} {arity : Nat} {sem : Effect Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The method body starts in the built-in function's realm. Trap and
callback heap effects survive the call on every completion. Faults are
materialized before restoring the caller's context stack. -/
def observe (r : Realm) (fn : ObjectId) (sem : Effect Value) : Effect Value :=
  fun h final out => match out with
  | .ok v => ∃ last, sem (enter h r fn) last (.ok v) ∧
      final = {last with contexts := h.contexts}
  | .error e => ∃ mid last reason, sem (enter h r fn) mid (.error reason) ∧
      Published r mid reason last e ∧ final = {last with contexts := h.contexts}

theorem observed (ins : Installed r h) (link : Link r h name arity code fn)
    (body : run dispatch (builtinCall r fn code recv args opts) = sem) :
    Runs dispatch h (publicCall r name recv args) final out ↔
      observe r fn sem h final out := by
  rw [ins.dispatch link,wrap,GlobalAudit.restored,← body]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,observe,enter,run]
  | error e =>
    simp only [expose_error,observe,enter,run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem entry (ins : Installed r h) (listed : (name,arity,op) ∈ arrayMethods) :
    ∃ fn, Link r h name arity (.array op) fn :=
  ins.methods _ _ _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,listed,rfl⟩)))

theorem method (ins : Installed r h) (link : Link r h name arity (.array op) fn)
    (body : run dispatch (arrayMethod r op recv args) = sem) :
    Runs dispatch h (publicCall r name recv args) final out ↔
      observe r fn sem h final out :=
  observed ins link body

theorem all_methods (ins : Installed r h) (listed : (name,arity,op) ∈ arrayMethods)
    (body : run dispatch (arrayMethod r op recv args) = sem) :
    ∃ fn, Link r h name arity (.array op) fn ∧
      ∀ final out, Runs dispatch h (publicCall r name recv args) final out ↔
        observe r fn sem h final out := by
  obtain ⟨fn,link⟩ := entry ins listed
  exact ⟨fn,link,fun _ _ => method ins link body⟩

end Ecma262.Runtime.ArrayPublic
