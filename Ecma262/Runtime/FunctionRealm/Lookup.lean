module

public import Ecma262.Runtime.HostLayer.Rejections.Events
public import Ecma262.Runtime.HostLayer.Fields.Jobs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionRealm
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- One inspection in GetFunctionRealm. Own realm slots take priority
over either kind of forwarding. A revoked proxy is the only throw. -/
def inspect (r : Realm) (c : Cell) : Outcome (ObjectId ⊕ Realm) :=
  match c.realm with
  | some realm => .ok (.inr realm)
  | none =>
    match c.flavor with
    | .bound target _ _ | .proxy (some (target,_)) => .ok (.inl target)
    | .proxy none => .error (.fault .typeError)
    | _ => .ok (.inr r)

inductive Lookup (r : Realm) (h : Heap) : ObjectId → Outcome Realm → Prop
  | owner (found : h.objects o = some c) (result : inspect r c = .ok (.inr realm)) :
      Lookup r h o (.ok realm)
  | revoked (found : h.objects o = some c) (result : inspect r c = .error e) :
      Lookup r h o (.error e)
  | forward (found : h.objects o = some c) (result : inspect r c = .ok (.inl target))
      (next : Lookup r h target out) : Lookup r h o out

variable {δ : Dispatch} {r : Realm} {h f : Heap} {o target : ObjectId} {c : Cell}
    {out other : Outcome Realm}

private def step (r : Realm) (o : ObjectId) : Program (ObjectId ⊕ Realm) :=
  Program.bind (read o) (fun c => .endWith (inspect r c))

private def raw (r : Realm) (o : ObjectId) : Program (ObjectId ⊕ Realm) := do
      let c ← read o
      if let some realm := c.realm then return (Sum.inr realm : ObjectId ⊕ Realm)
      match c.flavor with
      | .bound target _ _ => return .inl target
      | .proxy pair => return .inl (← validateNonRevokedProxy pair).1
      | _ => return .inr r

private theorem equivalent (r : Realm) : raw r = step r := by
  funext o
  unfold raw
  unfold step read Program.issue
  simp only [Bind.bind,Program.bind]
  congr 1
  funext res
  cases res with
  | error => rfl
  | ok cell =>
    cases realm : cell.realm <;> simp only [Program.bind,realm,inspect] <;> try rfl
    cases code : cell.flavor <;> try rfl
    case proxy pair => cases pair <;> rfl

private theorem one {ans : Outcome (ObjectId ⊕ Realm)} :
    Runs δ h (step r o) f ans ↔ f = h ∧ ∃ c, h.objects o = some c ∧ inspect r c = ans := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨c,found,rfl,eq⟩ := EnvironmentRecords.evidence cmd
      cases eq
      cases rest
      exact ⟨rfl,c,found,rfl⟩
  · rintro ⟨rfl,c,found,rfl⟩
    exact .step (.read found) .done

/-- Induct over a finite loop derivation without assuming termination
of every object graph. -/
private theorem fold {body : σ → Program (σ ⊕ α)} {ans : Outcome α}
    (run : Repeats δ h s body f ans)
    (P : Heap → σ → Heap → Outcome α → Prop)
    (stop : ∀ a x b v, Runs δ a (body x) b (.ok (.inr v)) → P a x b (.ok v))
    (fail : ∀ a x b e, Runs δ a (body x) b (.error e) → P a x b (.error e))
    (next : ∀ a x b y z v, Runs δ a (body x) b (.ok (.inl y)) → P b y z v → P a x z v) :
    P h s f ans := by
  induction run using Repeats.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True) with
  | stop run _ => exact stop _ _ _ _ run
  | abrupt run _ => exact fail _ _ _ _ run
  | more first _ _ ih => exact next _ _ _ _ _ _ first (ih P stop fail next)
  | _ => trivial

theorem lookup_iff : Runs δ h (getFunctionRealm r o) f out ↔ f = h ∧ Lookup r h o out := by
  change Runs δ h (Program.repeatFrom o (raw r)) f out ↔ _
  rw [equivalent,Conventions.repeat_iff]
  constructor
  · intro run
    refine fold run (fun a x b v => b = a ∧ Lookup r a x v) ?_ ?_ ?_
    · intro a x b v run
      obtain ⟨eq,_,found,done⟩ := one.mp run
      exact ⟨eq,.owner found done⟩
    · intro a x b e run
      obtain ⟨eq,_,found,revoked⟩ := one.mp run
      exact ⟨eq,.revoked found revoked⟩
    · intro a x b y z v run rest
      obtain ⟨rfl,_,found,go⟩ := one.mp run
      exact ⟨rest.1,.forward found go rest.2⟩
  · rintro ⟨rfl,path⟩
    induction path with
    | owner read done => exact .stop (one.mpr ⟨rfl,_,read,done⟩)
    | revoked read failed => exact .abrupt (one.mpr ⟨rfl,_,read,failed⟩)
    | forward read go _ ih => exact .more (one.mpr ⟨rfl,_,read,go⟩) ih

end Ecma262.Runtime.FunctionRealm
