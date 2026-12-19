module

public import Ecma262.Runtime.Runner.Series.Realms.Proof
public import Ecma262.Runtime.HostLayer.Globals
public import Ecma262.Runtime.TemplateAudit.History

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Series.Realms
open TemplateAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : RealmLayout.Policies} {δ : Dispatch} {h f : Heap} {r : Realm} {v : Value}

private def Allocated (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .newObject c, result => ∃ o, result = .ok o ∧ h.objects o = none ∧ f = h.set o c
  | _, _, _ => True

private theorem allocated {cmd : Command α} {result : Outcome α}
    (step : Executes δ h cmd f result) : Allocated h f cmd result := by
  cases step <;> try exact True.intro
  exact ⟨_,rfl,by assumption,rfl⟩

private theorem new_identity {pre : Heap} (hist : Extends (TemplateAudit.snapshot h)
    (TemplateAudit.snapshot pre)) (unused : pre.realms i = none) : h.realms i = none := by
  cases already : h.realms i with
  | none => rfl
  | some old =>
    have present : pre.realms i = some old := hist.realms already
    rw [unused] at present
    contradiction

/-- The successful realm initializer can neither reuse an existing identity
nor change the realm's agent. This applies to custom global object hooks too. -/
theorem initialization {hooks : RealmHooks} {lp la ld : Bool}
    (boot : Runs δ h (initializeHostDefinedRealm r hooks lp la ld) f (.ok ())) :
    h.realms r.identity = none ∧ r.agentSignifier = δ.host.agentSignifier ∧
    f.realms r.identity = some r := by
  unfold initializeHostDefinedRealm at boot
  obtain ⟨pre,_,core,tail⟩ := Series.split boot
  unfold RealmHooks.prepare at tail
  obtain ⟨registered,_,enter,rest⟩ := Series.split tail
  obtain ⟨fresh,owner,eq,_⟩ := HostLayer.startup (HostLayer.issue_iff.mp enter)
  refine ⟨new_identity (history core) fresh,owner,(history rest).realms ?_⟩
  simp only [eq,TemplateAudit.snapshot,HostLayer.registered,ite_true]

/-- A second or nested creation on the same agent cannot replace the first
realm, even if intervening user code throws or re-enters the host. -/
theorem fresh (made : Runs δ h (create p) f (.ok v)) :
    ∃ handle, v = .object handle ∧ h.realms (child p handle).identity = none ∧
      f.realms (child p handle).identity = some (child p handle) ∧
      (child p handle).agentSignifier = δ.host.agentSignifier ∧
      wellKnownSymbols (child p handle) = wellKnownSymbols (RealmLayout.realm p) ∧
      h.objects handle = none ∧ f.contexts = h.contexts := by
  obtain ⟨handle,a,b,c,d,rfl,alloc,boot,link,showHandle,rfl⟩ := created made
  obtain ⟨unused,owner,registered⟩ := initialization boot
  have keep := (history link).trans (history showHandle)
  obtain ⟨_,eq,free,store⟩ := allocated (HostLayer.issue_iff.mp alloc)
  cases eq
  exact ⟨handle,rfl,new_identity (history alloc) unused,keep.realms registered,owner,rfl,free,
    show a.contexts = h.contexts by rw [store]; rfl⟩

theorem two_calls {a b : Heap} {action : Program α} {res : Outcome α}
    {first second : ObjectId}
    (one : Runs δ h (create p) a (.ok (.object first)))
    (between : Runs δ a action b res)
    (two : Runs δ b (create p) f (.ok (.object second))) :
    first ≠ second ∧ (child p first).identity ≠ (child p second).identity ∧
    f.realms (child p first).identity = some (child p first) ∧
    f.realms (child p second).identity = some (child p second) := by
  obtain ⟨_,eq,_,live,_⟩ := fresh one
  cases eq
  obtain ⟨_,eq,absent,now,_⟩ := fresh two
  cases eq
  have holds : b.realms (child p first).identity = some (child p first) :=
    (history between).realms live
  have different : (child p first).identity ≠ (child p second).identity := by
    intro same
    rw [same,absent] at holds
    contradiction
  exact ⟨fun eq => different (congrArg (fun x => (child p x).identity) eq),different,
    (history two).realms holds,now⟩

end Ecma262.Runtime.Runner.Series.Realms
