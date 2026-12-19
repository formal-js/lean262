module

public import Ecma262.Runtime.Runner.Series.Realms.Evaluation
public import Ecma262.Runtime.BufferConstructors.Slots

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Series.Realms
open HostLayer.Builtins
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : RealmLayout.Policies} {r caller : Realm} {h f : Heap}
    {o : ObjectId} {c : Cell} {value recv : Value} {args : List Value} {text : JSString}
local notation "δ" => dispatch caller (host p)

/-- Renaming a method through its public descriptor cannot redirect the
host call or change realms. Only creation-time slots occur in the premises. -/
private theorem method_ok (d : Definition) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) (callable : c.callable = true)
    (body : (host p).methods h.contexts o c (.call recv args) =
      d.method o c (.call recv args)) :
    Runs δ h (invoke o (.call recv args)) f (.ok value) ↔
      ∃ mid, Runs δ {h with contexts := frame d.realm o :: h.contexts}
        (d.body o (.call recv) args) mid (.ok value) ∧ f = {mid with contexts := h.contexts} := by
  have route : HostLayer.Exotic.Routed δ := HostLayer.Exotic.ecma caller {} (host p) (some StableSort.policy)
  rw [route.delegated (m := .call recv args) live kind (fun _ => callable) callable rfl]
  change (∃ action, (host p).methods _ _ _ _ = some action ∧
    Runs δ h action f (.ok value)) ∧ _ ↔ _
  simp only [body,Definition.method,Option.some.injEq,exists_eq_left',
    GlobalAudit.restored,BufferConstructors.exposed_ok,Host.normalOrThrow,and_true]

theorem call_eval (live : h.objects o = some c) (kind : c.flavor = .hostExotic)
    (callable : c.callable = true) (realm : c.realm = some r)
    (name : c.initialName = some (lit "evalScript")) :
    Runs δ h (invoke o (.call recv (.string text :: args))) f (.ok value) ↔
      ∃ mid, Evaluated δ r {h with contexts := frame r o :: h.contexts}
        (.string text) mid (.normal (some value)) ∧ f = {mid with contexts := h.contexts} := by
  rw [method_ok (evalDefinition r) live kind callable]
  · simp only [← eval_normal]
    rfl
  · simp only [host,realm,name]; rfl

theorem call_create (live : h.objects o = some c) (kind : c.flavor = .hostExotic)
    (callable : c.callable = true) (realm : c.realm = some r)
    (name : c.initialName = some (lit "createRealm"))
    (run : Runs δ h (invoke o (.call recv args)) f (.ok value)) :
    ∃ handle, value = .object handle ∧ h.realms (child p handle).identity = none ∧
      f.realms (child p handle).identity = some (child p handle) ∧
      h.objects handle = none ∧ f.contexts = h.contexts := by
  rw [method_ok (definition p r) live kind callable] at run
  · obtain ⟨mid,ran,rfl⟩ := run
    obtain ⟨handle,eq,unused,stored,_,_,freshHandle,_⟩ := fresh (p := p) ran
    exact ⟨handle,eq,unused,stored,freshHandle,rfl⟩
  · simp only [host,realm,name]; rfl

theorem call_detach {obj : ObjectId} {buf : Cell} {slots : BufferSlots}
    (live : h.objects o = some c) (kind : c.flavor = .hostExotic)
    (callable : c.callable = true) (realm : c.realm = some r)
    (name : c.initialName = some (lit "detachArrayBuffer"))
    (known : h.objects obj = some buf) (data : buf.buffer = some slots)
    (localBlock : slots.isShared = false) (key : slots.detachKey = none) :
    Runs δ h (invoke o (.call recv (.object obj :: args))) f (.ok value) ↔
      f = h.set obj {buf with buffer := some (detachedSlots slots)} ∧ value = .undefined := by
  rw [method_ok (detachDefinition r) live kind callable]
  · let entered := {h with contexts := frame r o :: h.contexts}
    have same : entered.objects obj = some buf := known
    change (∃ mid, Runs δ entered (Program.bind (detachArrayBuffer obj)
      (fun _ => Program.done Value.undefined)) mid (.ok value) ∧
        f = {mid with contexts := h.contexts}) ↔ _
    simp only [Conventions.question_iff,BufferConstructors.detach_iff same data localBlock,key,
      detachKeyMatches,ite_true,reduceCtorEq,and_false,
      exists_false,or_false]
    constructor
    · rintro ⟨mid,⟨_,_,⟨rfl,_⟩,done⟩,rfl⟩
      cases done
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,⟨_,(),⟨rfl,True.intro⟩,.done⟩,rfl⟩
  · simp only [host,realm,name]; rfl

end Ecma262.Runtime.Runner.Series.Realms
