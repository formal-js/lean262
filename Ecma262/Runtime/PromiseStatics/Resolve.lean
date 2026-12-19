module

public import Ecma262.Runtime.PromiseStatics.Settlement

@[expose] public section

namespace Ecma262.Runtime.PromiseStatics
open ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {h mid final : Heap} {r : Realm} {x recv : Value}
    {ctor obj : ObjectId} {c : Cell}

def constructor (δ : Dispatch) (obj : ObjectId) :=
  method δ obj (.get (key "constructor") (.object obj))

/-- An object carrying a matching constructor property is returned
unchanged only after a successful brand test. No IsConstructor check
occurs on that path, even when the receiver is non-constructible. -/
def resolution (δ : Dispatch) (r : Realm) (ctor : ObjectId) (x : Value) : Effect ObjectId :=
  match x with
  | .object obj => fun h final out =>
    ∃ c, h.objects obj = some c ∧
      if c.hasPromiseState then
        (∃ e, constructor δ obj h final (.error e) ∧ out = .error e) ∨
        (constructor δ obj h final (.ok (.object ctor)) ∧ out = .ok obj) ∨
        ∃ mid other, constructor δ obj h mid (.ok other) ∧ other ≠ .object ctor ∧
          settle δ r (.object ctor) x false mid final out
      else settle δ r (.object ctor) x false h final out
  | _ => settle δ r (.object ctor) x false

theorem promise : PromiseAudit.promise δ r ctor x = resolution δ r ctor x := by
  cases x <;> simp only [PromiseAudit.promise,slot,followed_success,Bool.false_eq_true,
    ite_false,resolution,settled,ArgumentAudit.expectObject]
  funext a z out; apply propext
  constructor
  · rintro (⟨_,_,(⟨_,_,⟨_,live,rfl,eq⟩,rfl,brand⟩|⟨_,_,bad⟩),rest⟩|error)
    · cases eq; cases brand
      refine ⟨_,live,?_⟩
      split at rest <;> rename_i test
      · rw [ite_eq_left test]
        rcases rest with ⟨_,v,read,done⟩|bad
        · split at done
          · rename_i same; subst v; obtain ⟨rfl,rfl⟩ := done; exact .inr (.inl ⟨read,rfl⟩)
          · exact .inr (.inr ⟨_,_,read,by assumption,done⟩)
        · exact .inl bad
      · rw [ite_eq_right test]; exact rest
    · contradiction
    · simp [followed,objectSlot,success] at error
  · rintro ⟨cell,live,next⟩
    refine .inl ⟨a,cell.hasPromiseState,.inl ⟨a,cell,⟨_,live,rfl,rfl⟩,rfl,rfl⟩,?_⟩
    dsimp only
    split at next <;> rename_i test
    · rw [ite_eq_left test]
      rcases next with err|⟨read,rfl⟩|⟨_,_,read,diff,go⟩
      · exact .inr err
      · exact .inl ⟨_,_,read,by simp only [ite_true]; exact ⟨rfl,rfl⟩⟩
      · exact .inl ⟨_,_,read,by simpa only [diff,ite_false] using go⟩
    · rw [ite_eq_right test]; exact next

theorem resolve :
    run δ (PromiseFn.resolve r recv x) =
      (match recv with
      | .object ctor => wrap (resolution δ r ctor x)
      | _ => failure .typeError) := by
  rw [PromiseAudit.static_resolve]
  cases recv <;> simp only [ArgumentAudit.expectObject,followed_failure,followed_success,wrap,promise]

theorem identity (live : h.objects obj = some c) (branded : c.hasPromiseState = true)
    (read : constructor δ obj h final (.ok (.object ctor))) :
    Runs δ h (PromiseFn.resolve r (.object ctor) (.object obj)) final (.ok (.object obj)) := by
  change run δ _ _ _ _
  rw [resolve]
  exact .inl ⟨_,_,⟨_,live,by rw [ite_eq_left branded]; exact .inr (.inl ⟨read,rfl⟩)⟩,rfl,rfl⟩

theorem unbranded (live : h.objects obj = some c) (missing : c.hasPromiseState = false) :
    resolution δ r ctor (.object obj) h = settle δ r (.object ctor) (.object obj) false h := by
  funext z out
  simp [resolution,live,missing]

end Ecma262.Runtime.PromiseStatics
