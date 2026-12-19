module

public import Ecma262.Runtime.RegExpSplitAudit.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpSplitAudit
open ReferenceRecords StandardObjects WeakConstructors
open TemplateAudit (Exact)
open CollectionAbrupt (expose_error)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {r initial : Realm} {h z : Heap} {fn obj outer : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv bound : Value} {args : List Value} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

private theorem observe_wrap {body : Program Value} {sem : Effect Value}
    (eq : ∀ f out, Runs dispatch (enter h r fn) body f out ↔ sem (enter h r fn) f out) :
    Runs dispatch h (wrap r fn body) z out ↔ ArrayPublic.observe r fn sem h z out := by
  rw [wrap,GlobalAudit.restored]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,ArrayPublic.observe]
    exact exists_congr (fun _ => and_congr_left fun _ => eq _ _)
  | error e =>
    simp only [expose_error,ArrayPublic.observe]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,(eq _ _).mp go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,(eq _ _).mpr go,pub⟩,back⟩

theorem Link.call_iff (link : Link r h fn) :
    Runs dispatch h (call (.object fn) recv args) z out ↔
      ArrayPublic.observe r fn
        (algorithm dispatch r recv (argument args 0) (argument args 1)) h z out := by
  rw [link.code.call_iff]
  apply observe_wrap
  intro f result
  rw [←method_split]
  rfl

def publicCall (r : Realm) (recv : Value) (args : List Value) : Program Value := do
  call (← get r.regExpProto (.sym r.splitSymbol)) recv args

theorem installed (live : Installed r h) :
    ∃ fn, Link r h fn ∧ ∀ recv args z out, Runs dispatch h (publicCall r recv args) z out ↔
      ArrayPublic.observe r fn
        (algorithm dispatch r recv (argument args 0) (argument args 1)) h z out := by
  obtain ⟨fn,link⟩ := live
  refine ⟨_,link,?_⟩
  intro recv args z out
  unfold publicCall Runtime.get
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
    ProxyAudit.exact_bind (link.lookup (initial := initial) (opts := opts)
      (host := host) (policy := policy) _)]
  exact link.call_iff

theorem Link.getMethod (link : Link r h fn) (reg : Inherits r h obj) :
    Exact dispatch h (Runtime.getMethod r (.object obj) (.sym r.splitSymbol)) h (some fn) := by
  obtain ⟨c,found,_,_,callable,_⟩ := link.code.live
  have access : Exact dispatch h (getV r (.object obj) (.sym r.splitSymbol)) h (.object fn) :=
    link.inherited reg
  intro last result
  simp only [Runtime.getMethod,Bind.bind,ProxyAudit.exact_bind access,
    CollectionKeys.Methods.read_at found,callable,ite_true]
  exact ArrayInstances.done_iff

/-- The object branch of String.prototype.split performs GetMethod before
coercing either input. It calls the inherited RegExp method with its original
receiver as the first argument and the original limit as the second. -/
theorem handoff (link : Link r h fn) (reg : Inherits r h obj)
    (input : recv.requireObjectCoercible = .ok ()) :
    Runs dispatch h (StringFn.split r recv (.object obj) bound) z out ↔
      ArrayPublic.observe r fn (algorithm dispatch r (.object obj) recv bound) h z out := by
  have access := link.getMethod (initial := initial) (opts := opts) (host := host)
    (policy := policy) reg
  have allowed : Exact dispatch h (Program.fromResult recv.requireObjectCoercible) h () := by
    rw [input]
    exact Exact.done _ _ _
  simp only [StringFn.split,Bind.bind,ProxyAudit.exact_bind allowed,ProxyAudit.exact_bind access]
  exact link.call_iff (args := [recv,bound])

theorem public_handoff (code : StringAudit.Role.Spec r h (.method .split) outer)
    (link : Link r h fn) (reg : Inherits r h obj)
    (input : recv.requireObjectCoercible = .ok ()) :
    Runs dispatch h (call (.object outer) recv [.object obj,bound]) z out ↔
      ArrayPublic.observe r outer
        (ArrayPublic.observe r fn (algorithm dispatch r (.object obj) recv bound)) h z out := by
  rw [code.call_iff]
  apply observe_wrap
  intro f result
  have inner : Link r (enter h r outer) fn := ⟨link.proto,⟨link.code.live⟩⟩
  have inherited : Inherits r (enter h r outer) obj := ⟨reg.base⟩
  exact handoff inner inherited input

end Ecma262.Runtime.RegExpSplitAudit
