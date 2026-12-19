module

public import Ecma262.Runtime.RegExpConstructorAudit.Constructor
public import Ecma262.Runtime.RegExpPublic.Members

@[expose] public section

namespace Ecma262.Runtime.RegExpConstructorAudit
open RegExpPublic ReferenceRecords
open WeakConstructors (enter wrap)
open CollectionAbrupt (Published expose_error)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h final : Heap} {fn : ObjectId} {args : List Value}
    {recv : Value} {target : Option ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

def observe (r : Realm) (fn : ObjectId) (sem : Effect α) : Effect α :=
  fun h final out => match out with
  | .ok v => ∃ last, sem (enter h r fn) last (.ok v) ∧
      final = {last with contexts := h.contexts}
  | .error e => ∃ mid last reason, sem (enter h r fn) mid (.error reason) ∧
      Published r mid reason last e ∧ final = {last with contexts := h.contexts}

theorem observed {δ : Dispatch} {prog : Program α} {sem : Effect α}
    (body : run δ prog = sem) :
    Runs δ h (wrap r fn prog) final out ↔ observe r fn sem h final out := by
  rw [wrap,GlobalAudit.restored,← body]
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

def called (δ : Dispatch) (r : Realm) (args : List Value) : Effect Value :=
  followed (constructor δ r r.regExpConstructor none (argument args 0) (argument args 1))
    fun obj => success (.object obj)

theorem call_iff (ins : Installed r h) :
    Runs dispatch h (call (.object r.regExpConstructor) recv args) final out ↔
      ArrayPublic.observe r r.regExpConstructor (called dispatch r args) h final out := by
  rw [ins.ctor.call_iff]
  have eq : ArrayPublic.observe r r.regExpConstructor (called dispatch r args) =
      observe r r.regExpConstructor (called dispatch r args) := by
    funext h z answer; cases answer <;> rfl
  rw [eq]
  apply observed
  change run _ (Program.bind
    (regExpConstructor r r.regExpConstructor none (argument args 0) (argument args 1))
    (fun o => .done (Value.object o))) = _
  simp only [called,run_bind,run_constructor (RegExpInstances.ecma initial opts host policy),run_done]

def constructed (δ : Dispatch) (r : Realm) (args : List Value)
    (target : Option ObjectId) : Effect ObjectId :=
  followed (identify δ r (argument args 0))
    (create δ r (target.getD r.regExpConstructor) (argument args 0) (argument args 1))

theorem construct_iff (ins : Installed r h) :
    Runs dispatch h (Runtime.construct r.regExpConstructor args target) final out ↔
    observe r r.regExpConstructor (constructed dispatch r args target) h final out := by
  obtain ⟨c,found,owner,tag,_,enabled,_⟩ := ins.ctor.live
  have body : (dispatch).body h.contexts r.regExpConstructor c
      (.construct args (target.getD r.regExpConstructor)) =
    some (wrap r r.regExpConstructor (regExpConstructor r r.regExpConstructor
      (some (target.getD r.regExpConstructor)) (argument args 0) (argument args 1))) := by
    simp only [ecmaDispatch,runtimeDispatch,tag,builtinBody,owner,enabled,ite_true,Option.bind_some]
    rfl
  rw [Runtime.construct,StringInstances.invoke_iff found body]
  exact observed (run_constructor (RegExpInstances.ecma initial opts host policy))

end Ecma262.Runtime.RegExpConstructorAudit
