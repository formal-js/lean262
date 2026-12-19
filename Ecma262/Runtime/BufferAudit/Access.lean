module

public import Ecma262.Runtime.BufferAudit.Values
public import Ecma262.Runtime.BufferAudit.Pending

@[expose] public section

namespace Ecma262.Runtime.BufferAudit
open StandardObjects ReferenceRecords BufferConstructors WeakConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h z : Heap} {δ : Dispatch} {args : List Value}
    {o fn : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {recv v : Value} {access : SharedAccess}
    {c : Cell} {b : BufferSlots} {shared : Bool}
local notation "dispatch" => ecmaDispatch initial opts host policy

open TemplateAudit (Exact)

def staticCall (r : Realm) (recv : Value) (args : List Value) : Program Value := do
  call (← get r.arrayBufferConstructor (key "isView")) recv args

def probe : Value → Effect Value
  | .object obj => followed (objectSlot obj) fun c => success (.boolean c.hasViewedBuffer)
  | _ => success (.boolean false)

theorem run_probe :
    run δ (arrayBufferMethod r .isView recv args) = probe (argument args 0) := by
  simp only [arrayBufferMethod,Bind.bind,run_bind]
  cases argument args 0 <;> simp only [probe,arrayBufferIsView,Bind.bind,pure,
    run_bind,run_done,run_read,OperatorsAudit.followed_assoc,followed_success]

theorem static_iff (ins : Record r h false access) (recv : Value) (args : List Value) :
    ∃ g, Entry r h g (.arrayBuffer .isView) (lit "isView") 1 false ∧
      ∀ z out, Runs dispatch h (staticCall r recv args) z out ↔
        ArrayPublic.observe r g (probe (argument args 0)) h z out := by
  obtain ⟨g,label,desc,named,entry⟩ := ins.isView rfl
  have same : label = lit "isView" := Subtype.ext named
  subst label
  obtain ⟨c,found,_,kind,_⟩ := ins.constructor.live
  simp only [own,found,Option.bind_some] at desc
  have lookup : Exact dispatch h (get r.arrayBufferConstructor (key "isView")) h (.object g) := by
    apply ProxyAudit.exact_data found _ (w := true) (e := false) (b := true) desc
    simp [ecmaDispatch,runtimeDispatch,kind,builtinBody,ordinaryBody]
  refine ⟨g,entry,fun z out => ?_⟩
  rw [staticCall,show Bind.bind = @Program.bind Value Value from rfl,ProxyAudit.exact_bind lookup]
  exact BufferPublic.action (op := .isView) entry run_probe

theorem restore_exact {p : Program Value} {sem : Effect Value}
    (applied : ∀ z out, Runs δ h p z out ↔ ArrayPublic.observe r fn sem h z out)
    (body : ∀ last res, sem (enter h r fn) last res ↔ last = enter h r fn ∧ res = .ok v) :
    Exact δ h p h v := by
  intro z out
  rw [applied]
  cases out <;> simp [ArrayPublic.observe,body]
  constructor
  · rintro ⟨_,⟨rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨_,⟨rfl,rfl⟩,rfl⟩

theorem isView (ins : Record r h false access) (found : h.objects o = some c)
    (recv : Value) (rest : List Value) :
    Exact dispatch h (staticCall r recv (.object o :: rest)) h (.boolean c.hasViewedBuffer) := by
  obtain ⟨g,_,go⟩ := static_iff (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins recv (.object o :: rest)
  apply restore_exact go
  intro last res
  change probe (.object o) _ _ _ ↔ _
  simp [probe,followed,objectSlot,enter,found,success]
  grind

theorem primitive (ins : Record r h false access) (recv : Value)
    (scalar : ∀ o, argument args 0 ≠ .object o) :
    Exact dispatch h (staticCall r recv args) h (.boolean false) := by
  obtain ⟨g,_,go⟩ := static_iff (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins recv args
  apply restore_exact go
  intro last res
  cases test : argument args 0 <;> first | rfl | exact False.elim (scalar _ test)

namespace Field
def fetch (r : Realm) (recv : Value) (k : Field) :=
  invoke (proto k.sharedFlag r) (.get (.str k.label) recv)

theorem public_iff (k : Field) (ins : Record r h k.sharedFlag access) (recv : Value) :
    ∃ g label, label.val = (lit "get ").val ++ k.label.val ∧
      Entry r h g (.arrayBuffer k.op) label 0 false ∧
      ∀ z out, Runs dispatch h (fetch r recv k) z out ↔
        ArrayPublic.observe r g (query dispatch recv k) h z out := by
  obtain ⟨g,label,desc,named,entry⟩ := ins.methods _ k.listed
  obtain ⟨c,found,flavor,plain,_⟩ := ins.ordinary
  change own h (proto k.sharedFlag r) (.str k.label) = some ⟨.accessor (some g) none,false,true⟩ at desc
  simp only [own,found,Option.bind_some] at desc
  have seen : Exact dispatch h (invoke (proto k.sharedFlag r) (.own (.str k.label)))
      h (some ⟨.accessor (some g) none,false,true⟩) := by
    intro last result
    rw [StringInstances.invoke_iff found (p := .done (some ⟨.accessor (some g) none,false,true⟩))
      (by simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody,desc])]
    exact ArrayInstances.done_iff
  refine ⟨g,label,named,entry,fun z out => ?_⟩
  rw [fetch,StringInstances.invoke_iff found (p := ordinaryGet (proto k.sharedFlag r) (.str k.label) recv)
    (by simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody])]
  simp only [ordinaryGet,Bind.bind,ProxyAudit.exact_bind seen]
  exact BufferPublic.action (op := k.op) entry (run_query k)

end Field
end Ecma262.Runtime.BufferAudit
