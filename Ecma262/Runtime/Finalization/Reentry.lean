module

public import Ecma262.Runtime.Finalization.Bound

@[expose] public section

namespace Ecma262.Runtime.Finalization.Reentry
open WeakConstructors (Entry enter unregister_iff)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h f : Heap} {o invokeFn unregister cb held : ObjectId}
local notation "dispatch" => ecmaDispatch initial opts host policy

def first (held : ObjectId) : FinalizationCell := ⟨none,.object held,none⟩
def second (o : ObjectId) : FinalizationCell := ⟨none,.null,some (.object o)⟩

def registry (r : Realm) (cb : ObjectId) (cells : List FinalizationCell) : Cell :=
  {base := Ordinary.create (some (r.weakProto .registry)),realm := some r,
    finalization := some ⟨{callback := cb},cells⟩}

/-- A callback with no cyclic construction dependency. It invokes its
held value. The first held value is unregister.bind(registry, registry).
The second registration uses the registry itself as its unregister token. -/
structure Links (r : Realm) (h : Heap) (o invokeFn unregister cb held : ObjectId) : Prop where
  method : Entry r h invokeFn .functionCall (lit "call") 1 false
  unregisterEntry : Entry r h unregister (.weak .unregister) (lit "unregister") 1 false
  callback : h.objects cb = some (bound r invokeFn (.object invokeFn) [])
  heldValue : h.objects held = some (bound r unregister (.object o) [.object o])

theorem Links.after (links : Links r h o invokeFn unregister cb held)
    (found : h.objects o = some c) (kind : c.flavor = .ordinary) (replacement : Cell) :
    Links r (h.set o replacement) o invokeFn unregister cb held := by
  have different {i x} (entry : h.objects i = some x) (special : x.flavor ≠ .ordinary) : i ≠ o := by
    rintro rfl
    cases Option.some.inj (entry.symm.trans found)
    exact special kind
  have entryAt {i code label n} (entry : Entry r h i code label n false) :
      Entry r (h.set o replacement) i code label n false := by
    obtain ⟨_,seen,_,tag,_⟩ := entry.live
    exact entry.after (Heap.get_other _ _ _ _ (different seen (by rw [tag]; nofun)))
  refine ⟨entryAt links.method,entryAt links.unregisterEntry,?_,?_⟩
  · rw [Heap.get_other _ _ _ _ (different links.callback (by nofun)),links.callback]
  · rw [Heap.get_other _ _ _ _ (different links.heldValue (by nofun)),links.heldValue]

theorem unregister_call (links : Links r h o invokeFn unregister cb held)
    (found : h.objects o = some (registry r cb [second o])) :
    Runs dispatch h (hostCallJobCallback false {callback := cb} .undefined [.object held])
      (h.set o (registry r cb [])) (.ok (.boolean true)) := by
  let cell := registry r cb [second o]
  let slots : FinalizationSlots := ⟨{callback := cb},[second o]⟩
  let active := enter (enter h r invokeFn) r invokeFn
  let before := enter active r unregister
  have yes : Runs dispatch before (finalizationUnregister (.object o) (.object o))
      (before.set o (registry r cb [])) (.ok (.boolean true)) := by
    rw [unregister_iff (h := before) (slots := slots) found rfl]
    have take : ¬ ∀ a ∈ slots.cells, a.token ≠ some (.object o) :=
      fun no => no (second o) (.head _) rfl
    rw [ite_eq_left (show Identity.language before (.object o) = true from rfl),ite_eq_right take]
    have drop : withoutToken slots.cells (.object o) = [] := by simp [slots,second,withoutToken]
    rw [WeakConstructors.removed,drop]
    exact ⟨rfl,rfl⟩
  have direct := WeakConstructors.invoked (initial := initial) (host := host) (opts := opts)
    (policy := policy) (recv := .object o) (args := [.object o]) (links.unregisterEntry.after (final := active) rfl) yes
  have go := through_bound (h := active) (args := []) links.heldValue direct .undefined
  exact invoke_held links.method links.callback links.heldValue rfl go

def halfway (h : Heap) (r : Realm) (o cb : ObjectId) := h.set o (registry r cb [second o])
def emptied (h : Heap) (r : Realm) (o cb : ObjectId) := (halfway h r o cb).set o (registry r cb [])

theorem reenter (links : Links r h o invokeFn unregister cb held)
    (ordinary : r.browser = false)
    (found : h.objects o = some (registry r cb [first held,second o])) :
    let last := emptied h r o cb
    Cleanup dispatch o h [⟨h,last,.ok (.boolean true)⟩] last (.ok ()) ∧
    Runs dispatch h (finalizationJob o) last (.ok ()) ∧
    last.objects o = some (registry r cb []) ∧ last.cleanupErrors = h.cleanupErrors := by
  intro last
  have visit : Call dispatch o false {callback := cb} h last (.ok (.boolean true)) := by
    let slots : FinalizationSlots := ⟨{callback := cb},[first held,second o]⟩
    refine ⟨_,slots,0,first held,⟨found,rfl,rfl,rfl⟩,?_⟩
    exact unregister_call (links.after found rfl (registry r cb [second o])) (Heap.get_set ..)
  have walk : Cleanup dispatch o h [⟨h,last,.ok (.boolean true)⟩] last (.ok ()) := by
    refine ⟨_,⟨{callback := cb},[first held,second o]⟩,found,rfl,?_⟩
    change Visits _ _ r.browser _ _ _ _ _
    rw [ordinary]
    exact .more visit (.stop ⟨_,_,Heap.get_set ..,rfl⟩)
  exact ⟨walk,job_iff.mpr ⟨_,r,_,_,_,found,rfl,walk,rfl,rfl⟩,Heap.get_set ..,rfl⟩

end Ecma262.Runtime.Finalization.Reentry
