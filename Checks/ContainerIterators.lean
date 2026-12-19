import Ecma262.Runtime.ContainerIterators

namespace Checks.ContainerIterators
open Ecma262 Runtime Collections Runtime.ContainerIterators
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

private def q := Mode.map .value
private def data (xs : MapData) : Cell := {base := Ordinary.create none,mapStorage := some (.load xs)}
private def initial (r owner : Realm) (a b : Value) : Heap where
  envs := fun _ => none
  objects := fun o => match o.id with
    | 0 => some (data [some (.null,a),some (.undefined,b)])
    | 1 => some (builtinCell r q.method (some r.functionProto))
    | 2 => some (builtinCell owner q.successor (some owner.functionProto))
    | 3 => some (builtinCell owner (.map .delete) (some owner.functionProto))
    | 4 => some (builtinCell owner (.map .set) (some owner.functionProto))
    | _ => none

private def invoke (fn recv : Nat) (args : List Value := []) : Program Value :=
  call (.object ⟨fn⟩) (.object ⟨recv⟩) args

private theorem keep {h f : Heap} {fn g : ObjectId} {r : Realm} {op : Builtin}
    (same : Unchanged h f g) (sep : fn ≠ g) (ok : Installed h fn r op) : Installed f fn r op := by
  obtain ⟨c,present,rest⟩ := ok.live
  exact ⟨c,same fn c sep present,rest⟩

/-- Execute eight actual public calls. The unread value b disappears and its
replacement c is visited after the tombstone. A new key inserted after the
first done result cannot revive the iterator. No single-realm restriction. -/
theorem delete_reinsert (caller r owner : Realm) (a b c d : Value) :
    let δ := ecmaDispatch caller
    ∃ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇,
      Runs δ (initial r owner a b) (invoke 1 0) h₀ (.ok (.object ⟨5⟩)) ∧
      Runs δ h₀ (invoke 2 5) h₁ (.ok (.object ⟨6⟩)) ∧
      h₁.objects ⟨6⟩ = some (Enumeration.hasDone r a false) ∧
      Runs δ h₁ (invoke 3 0 [.undefined]) h₂ (.ok (.boolean true)) ∧
      Runs δ h₂ (invoke 4 0 [.undefined,c]) h₃ (.ok (.object ⟨0⟩)) ∧
      Runs δ h₃ (invoke 2 5) h₄ (.ok (.object ⟨7⟩)) ∧
      h₄.objects ⟨7⟩ = some (Enumeration.hasDone r c false) ∧
      Runs δ h₄ (invoke 2 5) h₅ (.ok (.object ⟨8⟩)) ∧
      h₅.objects ⟨8⟩ = some (Enumeration.hasDone owner .undefined true) ∧
      Runs δ h₅ (invoke 4 0 [.boolean true,d]) h₆ (.ok (.object ⟨0⟩)) ∧
      Runs δ h₆ (invoke 2 5) h₇ (.ok (.object ⟨9⟩)) ∧
      h₇.objects ⟨9⟩ = some (Enumeration.hasDone owner .undefined true) ∧
      h₇.generators ⟨5⟩ = none := by
  intro δ
  let xs : MapData := [some (.null,a),some (.undefined,b)]
  let ys : MapData := [some (.null,a),none]
  let zs : MapData := [some (.null,a),none,some (.undefined,c)]
  let h₀ := q.created r (initial r owner a b) ⟨0⟩ ⟨5⟩
  have ctor : Installed (initial r owner a b) ⟨1⟩ r q.method :=
    ⟨builtinCell r q.method (some r.functionProto),rfl,rfl,rfl,rfl⟩
  have next₀ : Installed h₀ ⟨2⟩ owner q.successor :=
    ⟨builtinCell owner q.successor (some owner.functionProto),rfl,rfl,rfl,rfl⟩
  have del₀ : Installed h₀ ⟨3⟩ owner (.map .delete) :=
    ⟨builtinCell owner (.map .delete) (some owner.functionProto),rfl,rfl,rfl,rfl⟩
  have put₀ : Installed h₀ ⟨4⟩ owner (.map .set) :=
    ⟨builtinCell owner (.map .set) (some owner.functionProto),rfl,rfl,rfl,rfl⟩
  obtain ⟨start,active₀,source₀⟩ := Mode.creation (caller := caller) (opts := {}) (host := {})
    (policy := none) (q := q) (o := ⟨0⟩) (g := ⟨5⟩) (c := data xs) (xs := xs) ctor rfl rfl rfl rfl []
  obtain ⟨h₁,first,active₁,got₁,_,same₁,_,free₁⟩ := Mode.advance (caller := caller) (opts := {})
    (host := {}) (policy := none) (xs := xs) (k := .null) (v := a) (j := 1) (id := ⟨6⟩)
    (pairId := ⟨6⟩) next₀ active₀ source₀ rfl rfl ⟨rfl,True.intro,fun _ _ e => by cases e⟩ []
  have source₁ := same₁ _ _ (by decide) source₀
  let h₂ := h₁.set ⟨0⟩ (data ys)
  let h₃ := h₂.set ⟨0⟩ (data zs)
  have del : Runs δ h₁ (invoke 3 0 [.undefined]) h₂ (.ok (.boolean true)) :=
    Mode.edit (q := q) (xs := xs) (.delete .undefined) (keep same₁ (by decide) del₀) source₁ rfl
  have put₂ : Installed h₂ ⟨4⟩ owner (.map .set) :=
    Mode.keepMethod (keep same₁ (by decide) put₀) (by decide) _
  have put : Runs δ h₂ (invoke 4 0 [.undefined,c]) h₃ (.ok (.object ⟨0⟩)) :=
    Mode.edit (q := q) (xs := ys) (.insert .undefined c) put₂ (h₁.get_set _ _) rfl
  have next₃ : Installed h₃ ⟨2⟩ owner q.successor :=
    Mode.keepMethod (Mode.keepMethod (o := ⟨0⟩) (keep same₁ (by decide) next₀) (by decide) _) (by decide) _
  have room₃ (z : ObjectId) (src : z ≠ ⟨0⟩) (result : z ≠ ⟨6⟩) (fresh : h₀.objects z = none) :
      h₃.objects z = none :=
    (h₂.get_other _ _ _ src).trans ((h₁.get_other _ _ _ src).trans (free₁ _ result result fresh))
  obtain ⟨h₄,second,active₄,got₄,_,same₄,_,free₄⟩ := Mode.advance (caller := caller) (opts := {})
    (host := {}) (policy := none) (xs := zs) (k := .undefined) (v := c) (j := 3) (id := ⟨7⟩)
    (pairId := ⟨7⟩) next₃ ((active₁.mutate (data ys)).mutate (data zs)) (h₂.get_set _ _) rfl rfl
    ⟨room₃ _ (by decide) (by decide) rfl,True.intro,fun _ _ e => by cases e⟩ []
  have next₄ := keep same₄ (by decide) next₃
  have source₄ := same₄ ⟨0⟩ (data zs) (by decide) (h₂.get_set _ _)
  have put₃ : Installed h₃ ⟨4⟩ owner (.map .set) := Mode.keepMethod put₂ (by decide) _
  let h₅ := Enumeration.publish owner (q.closed r h₄ ⟨5⟩) ⟨8⟩ .undefined true
  obtain ⟨stop,ended,got₅,same₅⟩ := Mode.finish (caller := caller) (opts := {}) (host := {})
    (policy := none) (xs := zs) (id := ⟨8⟩) next₄ active₄ source₄ rfl rfl
    (free₄ _ (by decide) (by decide) (room₃ _ (by decide) (by decide) rfl)) []
  let after := data (Collections.put (.boolean true) d zs)
  let h₆ := h₅.set ⟨0⟩ after
  have more : Runs δ h₅ (invoke 4 0 [.boolean true,d]) h₆ (.ok (.object ⟨0⟩)) :=
    Mode.edit (q := q) (xs := zs) (.insert (.boolean true) d)
      (keep same₅ (by decide) (keep same₄ (by decide) put₃)) (same₅ _ _ (by decide) source₄) rfl
  have next₆ : Installed h₆ ⟨2⟩ owner q.successor :=
    Mode.keepMethod (keep same₅ (by decide) next₄) (by decide) _
  have empty : h₄.objects ⟨9⟩ = none :=
    free₄ _ (by decide) (by decide) (room₃ _ (by decide) (by decide) rfl)
  obtain ⟨last,finished,got₇⟩ := Mode.again (caller := caller) (opts := {}) (host := {})
    (policy := none) (id := ⟨9⟩) next₆ (ended.mutate (o := ⟨0⟩) (by decide) after) empty []
  exact ⟨_,_,_,_,_,_,_,_,start,first,got₁,del,put,second,got₄,stop,got₅,more,last,got₇,finished.released⟩

private def fixture (r owner : Realm) (src : Cell) (op next : Builtin) : Heap where
  envs := fun _ => none
  objects := fun o => match o.id with
    | 0 => some src
    | 1 => some (builtinCell r op (some r.functionProto))
    | 2 => some (builtinCell owner next (some owner.functionProto))
    | _ => none

private def oneSet (k : Value) : Cell :=
  {base := Ordinary.create none,setStorage := some (.load [none,some (k,())])}

/-- Set entries skip a deleted slot and yield two copies of the key
in an actual Array allocated in the creator's realm. -/
theorem entries (caller r owner : Realm) (k : Value) :
    let δ := ecmaDispatch caller
    let h := fixture r owner (oneSet k) (.set (.iter true)) .setNext
    ∃ i f pair,
      Runs δ h (invoke 1 0) i (.ok (.object ⟨3⟩)) ∧
      Runs δ i (invoke 2 3) f (.ok (.object ⟨4⟩)) ∧
      f.objects ⟨4⟩ = some (Enumeration.hasDone r (.object ⟨5⟩) false) ∧
      f.objects ⟨5⟩ = some pair ∧ StandardConstructors.Array.Contents r.arrayProto 2 [k,k] pair := by
  intro δ h
  let mode := Mode.set true
  have ctor : Installed h ⟨1⟩ r mode.method :=
    ⟨builtinCell r mode.method (some r.functionProto),rfl,rfl,rfl,rfl⟩
  obtain ⟨start,active,seen⟩ := Mode.creation (caller := caller) (opts := {}) (host := {})
    (policy := none) (q := mode) (o := ⟨0⟩) (g := ⟨3⟩) (c := oneSet k)
    (xs := [none,some (k,())]) ctor rfl rfl rfl rfl []
  have method : Installed (mode.created r h ⟨0⟩ ⟨3⟩) ⟨2⟩ owner mode.successor :=
    ⟨builtinCell owner mode.successor (some owner.functionProto),rfl,rfl,rfl,rfl⟩
  obtain ⟨f,run,_,result,pair,_⟩ := Mode.advance (caller := caller) (opts := {}) (host := {})
    (policy := none) (xs := [none,some (k,())]) (k := k) (v := ()) (j := 2) (id := ⟨4⟩)
    (pairId := ⟨5⟩) method active seen rfl rfl ⟨rfl,rfl,fun _ _ _ => by decide⟩ []
  exact ⟨_,_,pairCell r k k,start,run,result,pair⟩

/-- Creating an iterator for an empty array does not commit the first
next call to an empty result. Install index zero after creation. -/
theorem append (caller r owner : Realm) (v : Value) :
    let δ := ecmaDispatch caller
    let h := fixture r owner (ArrayInstances.initial r 0) (.arrayIter .value) .arrayNext
    ∃ i key mid f,
      Runs δ h (invoke 1 0) i (.ok (.object ⟨3⟩)) ∧
      Runs δ i (indexKey 0) i (.ok key) ∧
      Runs δ i (createDataPropertyOrThrow ⟨0⟩ key v) mid (.ok ()) ∧
      Runs δ mid (invoke 2 3) f (.ok (.object ⟨4⟩)) ∧
      f.objects ⟨4⟩ = some (Enumeration.hasDone owner v false) := by
  intro δ h
  have ctor : Installed h ⟨1⟩ r (.arrayIter .value) :=
    ⟨builtinCell r (.arrayIter .value) (some r.functionProto),rfl,rfl,rfl,rfl⟩
  obtain ⟨start,iter⟩ := ContainerIterators.Array.create (caller := caller) (opts := {})
    (host := {}) (policy := none) (g := ⟨3⟩) ctor rfl ⟨0⟩ []
  let i := h.set ⟨3⟩ (StandardConstructors.Generic.iterCell r ⟨0⟩ .value)
  have method : Installed i ⟨2⟩ owner .arrayNext :=
    ⟨builtinCell owner .arrayNext (some owner.functionProto),rfl,rfl,rfl,rfl⟩
  obtain ⟨key,mid,f,lookup,put,run,result,_⟩ :=
    ContainerIterators.Array.append_before_next (caller := caller) (opts := {}) (host := {})
      (policy := none) (o := ⟨0⟩) (id := ⟨4⟩) method rfl (DestructuringAudit.Fresh.ready_new r)
      (by decide) iter rfl (by decide) rfl v
  exact ⟨_,_,_,_,start,lookup,put,run,result⟩

end Checks.ContainerIterators
