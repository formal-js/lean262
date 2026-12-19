module

public import Ecma262.Runtime.RegExpConstructorAudit.Public
public import Ecma262.Runtime.RegExpConstructorAudit.Display
public import Ecma262.Runtime.ProxyAudit.Access

@[expose] public section

namespace Ecma262.Runtime.RegExpConstructorAudit
open StandardObjects ReferenceRecords RegExpPublic

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h final : Heap} {fn : ObjectId} {args : List Value}
    {recv : Value} {k : Key} {obj : ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

inductive Flag where
  | d | g | i | m | s | u | v | y
  deriving DecidableEq

def Flag.member : Flag → Member
  | .d => .hasIndices
  | .g => .global
  | .i => .ignoreCase
  | .m => .multiline
  | .s => .dotAll
  | .u => .unicode
  | .v => .unicodeSets
  | .y => .sticky

def Flag.letter : Flag → Unit16
  | .d => 100
  | .g => 103
  | .i => 105
  | .m => 109
  | .s => 115
  | .u => 117
  | .v => 118
  | .y => 121

inductive Access where
  | bit (flag : Flag) | flags | source

def Access.member : Access → Member
  | .bit flag => flag.member
  | .flags => .flags
  | .source => .source

def Access.effect (δ : Dispatch) (r : Realm) (recv : Value) : Access → Effect Value
  | .bit flag => hasFlag r recv flag.letter
  | .flags => RegExpConstructorAudit.flags δ r recv
  | .source => RegExpConstructorAudit.source r recv

variable {op : Access}

theorem Access.descriptor (op : Access) (r : Realm) (fn : ObjectId) :
    op.member.active r = true ∧ op.member.target r = r.regExpProto ∧
    op.member.descriptor fn = ⟨.accessor (some fn) none,false,true⟩ := by
  rcases op with ((_ | _ | _ | _ | _ | _ | _ | _) | _ | _) <;> exact ⟨rfl,rfl,rfl⟩

theorem Access.body (op : Access) :
    run dispatch (builtinCall r fn op.member.code recv args opts) =
      Access.effect dispatch r recv op := by
  cases op with
  | bit flag => cases flag <;> exact run_hasFlag
  | flags => exact run_flags
  | source => exact run_source

/-- Direct access on the prototype with arbitrary receiver, including a
receiver passed by an inherited property lookup. -/
def access (r : Realm) (op : Access) (recv : Value) :=
  invoke r.regExpProto (.get (op.member.position r) recv)

theorem fetch (ins : Installed r h) (link : Link r h op.member fn) :
    Runs dispatch h (access r op recv) final out ↔
      Runs dispatch h (call (.object fn) recv []) final out := by
  obtain ⟨c,found,flavor,plain,_⟩ := ins.prototype
  have desc := link.1
  obtain ⟨_,target,prop⟩ := op.descriptor r fn
  simp only [target,prop,own,found,Option.bind_some] at desc
  let k := op.member.position r
  have read : TemplateAudit.Exact dispatch h (invoke r.regExpProto (.own k))
      h (some ⟨.accessor (some fn) none,false,true⟩) := by
    intro last result
    rw [StringInstances.invoke_iff found (p := .done (some ⟨.accessor (some fn) none,false,true⟩))
      (by simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody,desc,k])]
    exact ArrayInstances.done_iff
  rw [access,StringInstances.invoke_iff found (p := ordinaryGet r.regExpProto k recv)
    (by simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody,k])]
  simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind read,k]

theorem access_iff (ins : Installed r h) (link : Link r h op.member fn) :
    Runs dispatch h (access r op recv) final out ↔
      observe r fn (Access.effect dispatch r recv op) h final out := by
  rw [fetch (op := op) ins link,link.2.call_iff]
  exact observed op.body

theorem getters (ins : Installed r h) (op : Access) :
    ∃ fn, Link r h op.member fn ∧ ∀ recv final out,
      Runs dispatch h (access r op recv) final out ↔
        observe r fn (Access.effect dispatch r recv op) h final out := by
  obtain ⟨fn,link⟩ := ins.members op.member (op.descriptor r r.regExpProto).1
  exact ⟨fn,link,fun _ _ _ => access_iff (op := op) ins link⟩

def showPattern (r : Realm) (recv : Value) (args : List Value) : Program Value := do
  call (← get r.regExpProto (key "toString")) recv args

theorem display_iff (ins : Installed r h) (link : Link r h .toString fn) :
    Runs dispatch h (showPattern r recv args) final out ↔
      observe r fn (display dispatch r recv) h final out := by
  obtain ⟨c,found,ordinary,plain,_⟩ := ins.prototype
  have desc : own h r.regExpProto (key "toString") =
      some (Attributes.data {} (.object fn)) := link.1
  simp only [own,found,Option.bind_some,Attributes.data] at desc
  have read : TemplateAudit.Exact dispatch h (get r.regExpProto (key "toString")) h (.object fn) := by
    apply ProxyAudit.exact_data found _ desc
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,plain,ordinaryBody]
  simp only [showPattern,Bind.bind,ProxyAudit.exact_bind read,link.2.call_iff]
  exact observed run_display

theorem installed_display (ins : Installed r h) :
    ∃ fn, Link r h .toString fn ∧ ∀ recv args final out,
      Runs dispatch h (showPattern r recv args) final out ↔
        observe r fn (display dispatch r recv) h final out := by
  obtain ⟨fn,link⟩ := ins.members .toString rfl
  exact ⟨fn,link,fun _ _ _ _ => display_iff ins link⟩

end Ecma262.Runtime.RegExpConstructorAudit
