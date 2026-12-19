module

public import Ecma262.Runtime.FunctionRealm.Lookup

@[expose] public section

namespace Ecma262.Runtime.FunctionRealm
open HostLayer.Fields
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {δ : Dispatch} {r : Realm} {h f : Heap} {o target : ObjectId} {c : Cell}
    {out other : Outcome Realm} {cb : JobCallback}

theorem Lookup.unique (a : Lookup r h o out) (b : Lookup r h o other) : out = other := by
  induction a generalizing other with
  | owner live done | revoked live done =>
    cases b <;> rename_i _ _ _ <;> grind
  | forward live more _ ih =>
    cases b with
    | owner found result | revoked found result => grind
    | forward found go next =>
      cases Option.some.inj (found.symm.trans live)
      cases Sum.inl.inj (Except.ok.inj (go.symm.trans more))
      exact ih next

theorem Lookup.only_throw (bad : Lookup r h o (.error e)) :
    e = .fault .typeError ∧ ∃ obj c, h.objects obj = some c ∧ c.realm = none ∧
      c.flavor = .proxy none := by
  generalize eq : (Except.error e : Outcome Realm) = result at bad
  induction bad with
  | owner => cases eq
  | forward _ _ _ ih => exact ih eq
  | @revoked obj c err live bad =>
    cases eq
    unfold inspect at bad
    split at bad
    · contradiction
    · rename_i none
      split at bad <;> try contradiction
      exact ⟨(Except.error.inj bad).symm,obj,c,live,none,by assumption⟩

theorem Lookup.no_loop {S : ObjectId → Prop} (x : S o)
    (closed : ∀ i, S i → ∀ c, h.objects i = some c →
      ∃ j, inspect r c = .ok (.inl j) ∧ S j) : ¬Lookup r h o out := by
  intro path
  induction path with
  | owner live done | revoked live done =>
    obtain ⟨_,go,_⟩ := closed _ x _ live
    rw [go] at done
    cases done
  | forward live go _ ih =>
    obtain ⟨_,eq,mem⟩ := closed _ x _ live
    rw [eq] at go
    cases go
    exact ih mem

def fallback (r : Realm) : Outcome Realm → Realm
  | .ok owner => owner
  | .error _ => r

theorem job_iff :
    Runs δ h (jobRealm r cb) f out ↔
      f = h ∧ ∃ result, Lookup r h cb.callback result ∧ out = .ok (fallback r result) := by
  constructor
  · intro work
    obtain ⟨_,_,read,rest⟩ := Conventions.steps_iff.mp work
    obtain ⟨res,rfl,looked⟩ := JobCallback.uncapture read
    obtain ⟨rfl,path⟩ := lookup_iff.mp looked
    cases res <;> cases rest <;> exact ⟨rfl,_,path,rfl⟩
  · rintro ⟨eq,res,path,rfl⟩; subst f
    have lookup : Runs δ h (getFunctionRealm r cb.callback) h res := lookup_iff.mpr ⟨rfl,path⟩
    exact lookup.capture.bind_normal (by cases res <;> exact .done)

theorem Lookup.posts (path : Lookup r h cb.callback out)
    (arg : Value) (cap : Option PromiseCapability) (reject : Bool) (obj other : ObjectId) :
    let realm := some (fallback r out)
    let recd : PromiseReaction := ⟨cap,reject,some cb⟩
    Runs δ h (enqueueReaction r recd arg) (posted h (.reaction recd arg) realm) (.ok ()) ∧
    Runs δ h (enqueueThenable r obj other cb) (posted h (.thenable obj other cb) realm) (.ok ()) := by
  have found : Runs δ h (jobRealm r cb) h (.ok (fallback r out)) :=
    job_iff.mpr ⟨rfl,_,path,rfl⟩
  exact ⟨reaction found,thenable found⟩

end Ecma262.Runtime.FunctionRealm
