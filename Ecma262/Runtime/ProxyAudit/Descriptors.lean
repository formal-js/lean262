module

public import Ecma262.Runtime.ProxyAudit.Effects

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open ReferenceRecords
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000
variable {δ : Dispatch}

/-- Both descriptor traps check compatibility. A trap cannot claim to
lock a previously configurable property or to freeze a writable,
non-configurable data property before the target actually does so. -/
def permits (ext : Bool) (old : Option Property) (d : Descriptor) : Bool :=
  d.compatible ext old &&
    ((d.configurable != some false) || old.any (!·.configurable)) &&
    !old.any (fun p => Proxy.forbiddenFreeze p d)

theorem freeze_iff (p : Property) (d : Descriptor) :
    Proxy.forbiddenFreeze p d = true ↔ p.configurable = false ∧
    (∃ v, p.fields = .data v true) ∧ (∃ v, d.fields = .data v (some false)) := by
  rcases p with ⟨⟨_,_|_⟩|⟨_,_⟩,_,_⟩ <;> rcases d with ⟨⟨_,_|(_|_)⟩|⟨_,_⟩,_,_⟩ <;>
    simp [Proxy.forbiddenFreeze]

theorem merge_full (p q : Property) : (fullDescriptor q).merge p = q := by
  rcases p with ⟨_|_,_,_⟩ <;> rcases q with ⟨_|_,_,_⟩ <;> rfl

theorem missing (ext : Bool) (d : Descriptor) :
    permits ext none d = true ↔ ext = true ∧ d.configurable ≠ some false := by
  cases ext <;> simp [permits,Descriptor.compatible,Descriptor.validate]

theorem existing (ext : Bool) (p : Property) (d : Descriptor) :
    permits ext (some p) d = true ↔
      Descriptor.allowed p (d.merge p) = true ∧
      (d.configurable = some false → p.configurable = false) ∧
      Proxy.forbiddenFreeze p d = false := by
  simp only [permits,Descriptor.compatible,Descriptor.validate,Option.any_some]
  cases Descriptor.allowed p (d.merge p) <;> cases p.configurable <;> simp

theorem stable {p q : Property} {ext : Bool} (locked : p.configurable = false)
    (ok : permits ext (some p) (fullDescriptor q) = true) :
    q.configurable = false ∧ q.enumerable = p.enumerable ∧
    match p.fields,q.fields with
    | .data v w, .data v' w' => w' = w ∧ (w = false → v' = v)
    | .accessor g s, .accessor g' s' => g' = g ∧ s' = s
    | _, _ => False := by
  rw [existing,merge_full] at ok
  rcases p with ⟨⟨_,_|_⟩|⟨_,_⟩,_,_⟩ <;> rcases q with ⟨⟨_,_|_⟩|⟨_,_⟩,_,_⟩ <;>
    simp [Descriptor.allowed,Value.sameValue,Proxy.forbiddenFreeze,fullDescriptor] at * <;> grind

theorem accepted_definition {p : Property} {ext : Bool} {d : Descriptor}
    (locked : p.configurable = false) (ok : permits ext (some p) d = true) (k : Key) :
    Invariants.respectsProperty k p (.defineOwn k d) true = true := by
  have allowed := ((existing _ _ _).mp ok).1
  have valid : d.validate ext (some p) = some (d.merge p) := by
    simp [Descriptor.validate,allowed]
  rcases p with ⟨⟨v,_|_⟩|⟨g,s⟩,en,c⟩ <;> change c = false at locked <;> subst c
  · simpa [Invariants.respectsProperty,Invariants.definitionPermitted] using
      Descriptor.frozen_data _ _ _ _ _ valid
  · simp [Invariants.respectsProperty,Invariants.definitionPermitted]
  · simpa [Invariants.respectsProperty,Invariants.definitionPermitted] using
      Descriptor.frozen_accessor _ _ _ _ _ _ valid

theorem define_eq (a : Trap) (k : Key) (d : Descriptor) :
    run δ (Proxy.defineOwn k d a) =
      followed (run δ (fromPropertyDescriptor a.r (some d))) fun attrs =>
      followed (boolean δ a [keyValue k,attrs]) fun ok =>
      if ok then
        followed (method δ a.target (.own k)) fun old =>
        followed (method δ a.target .extensible) fun ext =>
        guardResult (permits ext old d = true) true
      else success false := by
  simp only [Proxy.defineOwn,Bind.bind,pure,run_bind,boolean_eq]
  congr 1
  funext attrs
  congr 1
  funext ok
  cases ok
  · exact run_done _
  simp only [ite_true,run_bind,isExtensible,run_invoke]
  congr 1
  funext old
  congr 1
  funext ext
  cases old with
  | none =>
    simp only [guardResult,missing]
    cases ext <;> by_cases cfg : d.configurable = some false <;>
      simp [cfg,run_done,run_raise]
  | some old =>
    simp only [guardResult,permits,Option.any_some]
    by_cases comp : d.compatible ext (some old) = true <;>
      by_cases fixed : old.configurable = true <;>
      by_cases freeze : Proxy.forbiddenFreeze old d = true <;>
      by_cases cfg : d.configurable = some false <;>
      simp [cfg,comp,fixed,freeze,run_done,run_raise]

def reported (δ : Dispatch) (a : Trap) (obj : ObjectId) (old : Option Property) :=
  followed (method δ a.target .extensible) fun ext =>
  followed (run δ (toPropertyDescriptor a.r (.object obj))) fun d =>
    guardResult (permits ext old (fullDescriptor d.complete) = true) (some d.complete)

theorem no_new_lock {ext : Bool} {q : Property}
    (ok : permits ext none (fullDescriptor q) = true) :
    ext = true ∧ q.configurable = true := by
  simpa [missing,fullDescriptor] using ok

theorem prevents_freeze {ext : Bool} {p q : Property} (cfg : q.configurable = true)
    (ok : (fullDescriptor q).compatible ext (some p) = true) :
    Proxy.forbiddenFreeze p (fullDescriptor q) = false := by
  have yes : p.configurable = true := by
    simp [Descriptor.compatible,Descriptor.validate,merge_full,Descriptor.allowed,cfg] at ok
    exact ok
  simp [Bool.eq_false_iff,freeze_iff,yes]

theorem own_eq (a : Trap) (k : Key) :
    run δ (Proxy.own k a) =
      followed (handler δ a [keyValue k]) fun value =>
        match value with
        | .undefined => followed (absent δ a.target k) fun _ => success none
        | .object obj => followed (method δ a.target (.own k)) (reported δ a obj)
        | _ => failure .typeError := by
  simp only [Proxy.own,Bind.bind,pure,run_bind,handler_eq]
  congr 1
  funext value
  cases value <;> try exact run_raise _
  case undefined =>
    simp [Value.kind,run_bind,run_invoke,hide_eq,run_done,absent,CallAudit.followed_assoc]
  case object obj =>
    simp only [Value.kind,ne_eq,not_true_eq_false,false_and,ite_false,reduceCtorEq,run_bind,
      isExtensible,run_invoke]
    congr 1
    funext old
    congr 1
    funext ext
    congr 1
    funext d
    generalize d.complete = q
    by_cases compatible : (fullDescriptor q).compatible ext old = true
    · cases old with
      | none =>
        by_cases cfg : q.configurable = true <;>
          simp [guardResult,permits,compatible,cfg,show (fullDescriptor q).configurable =
            some q.configurable from rfl,run_done,run_raise]
      | some p =>
        by_cases cfg : q.configurable = true
        · have ok := prevents_freeze cfg compatible
          simp [guardResult,permits,compatible,cfg,ok,show (fullDescriptor q).configurable =
            some q.configurable from rfl,run_done]
        · by_cases fixed : p.configurable = true <;>
            by_cases fr : Proxy.forbiddenFreeze p (fullDescriptor q) = true <;>
            simp [guardResult,permits,compatible,cfg,fr,fixed,show (fullDescriptor q).configurable =
              some q.configurable from rfl,run_done,run_raise]
    · simp [guardResult,permits,compatible,run_raise]

end Ecma262.Runtime.ProxyAudit
