module

public import Ecma262.Runtime.ProxyReentry.History
public import Ecma262.Runtime.InvariantAudit.InheritedLookup

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ProxyReentry
open ReferenceRecords ProxyAudit
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Invariants InvariantAudit
variable {act : Response} {h i f : Heap} {s : Invariants.History} {a : Trap} {t u : ObjectId}
  {v : Value} {k j : Key} {old : Option Property} {p b : Property} {m : Method α} {x : α}

open InvariantAudit.Inherited (OrdinaryAt)
variable {δ : Dispatch} {c : Cell}

private theorem justified (facts : Records s c.base) (ans : Answer h f t c m x) :
    Fits s m x ∧ prototype s m x := by
  refine ⟨⟨normal_ok facts ans,fun _ _ mem => property facts mem ans⟩,?_⟩
  cases m <;> try exact True.intro
  case getProto =>
    intro p eq
    exact (facts.prototype p eq).2.symm.trans ans.2.symm

private theorem get_allowed {recv : Value} (here : OrdinaryAt δ h t c)
    (run : Runs δ h (invoke t (.get k recv)) f (.ok v))
    (fixed : p.configurable = false) (found : c.base.own k = some b)
    (allowed : Descriptor.allowed p b = true) : Proxy.validGet v (some p) = true := by
  rcases (locked fixed allowed).2 with ⟨old,eq⟩|rfl
  · rcases p with ⟨_,_,_|_⟩ <;> cases eq <;> rfl
  by_cases plain : Inherited.readable (some b)
  · have exact := ((Inherited.Path.hit here found).get plain recv _ _).mp run
    cases Except.ok.inj exact.2
    rcases b with ⟨_|_,_,_⟩ <;> exact get_valid fixed allowed
  rcases b with ⟨⟨_,_⟩|⟨_|_,_⟩,_,_|_⟩ <;> first | rfl | exact False.elim (plain True.intro)

private theorem set_allowed {recv : Value} {ok : Bool} (here : OrdinaryAt δ h t c)
    (run : Runs δ h (invoke t (.set k v recv)) f (.ok ok))
    (fixed : p.configurable = false) (found : c.base.own k = some b)
    (allowed : Descriptor.allowed p b = true) : (!ok || Proxy.validSet v (some p)) = true := by
  rcases (locked fixed allowed).2 with ⟨old,eq⟩|rfl
  · rcases p with ⟨_,_,_|_⟩ <;> cases eq <;> simp [Proxy.validSet]
  rw [StringInstances.invoke_iff here.live (p := ordinarySet t k v recv)
    (here.methods (.set k v recv) True.intro)] at run
  simp only [ordinarySet,Bind.bind,exact_bind (here.own k),found] at run
  rcases b with ⟨⟨_,_|_⟩|⟨_,_|_⟩,_,_|_⟩ <;> first | simp [Proxy.validSet] | skip
  all_goals
    have stopped : ok = false := Except.ok.inj (ArrayInstances.done_iff.mp run).2
    simp [stopped]

/-- No restrictions on getter or setter code, on the receiver, or on
the prototype chain. Only frozen properties constrain the normal result.
If a protected key requires a fixed result then the ordinary algorithm
already determines it at the first object, before any user code. -/
theorem ordinary (here : OrdinaryAt δ h t c) (facts : Records s c.base)
    (run : Runs δ h (invoke t m) f (.ok x)) : Fits s m x ∧ prototype s m x := by
  cases m with
  | call | construct | protoCycle | isArray | prevent =>
    exact ⟨⟨rfl,fun _ _ _ => rfl⟩,True.intro⟩
  | getProto =>
    obtain ⟨same,eq⟩ := (here.parent _ _).mp run
    exact justified (t := t) (h := h) (f := f) facts (m := .getProto) ⟨same,Except.ok.inj eq⟩
  | setProto new =>
    refine justified (h := h) (f := f) (t := t) (m := .setProto new) facts ?_
    intro closed yes
    rw [StringInstances.invoke_iff here.live (p := ordinarySetPrototypeOf t c new)
      (here.methods (.setProto new) True.intro)] at run
    by_cases eq : c.base.prototype = new
    · exact eq
    simp only [ordinarySetPrototypeOf,eq,ite_false,closed,Bool.not_false,ite_true] at run
    have fail : x = false := Except.ok.inj (ArrayInstances.done_iff.mp run).2
    exact Bool.noConfusion (yes.symm.trans fail)
  | extensible =>
    rw [StringInstances.invoke_iff here.live (p := .done c.base.extensible) (here.methods .extensible True.intro)] at run
    obtain ⟨same,eq⟩ := ArrayInstances.done_iff.mp run
    exact justified (h := h) (f := f) (t := t) facts (m := .extensible) ⟨same,Except.ok.inj eq⟩
  | ownKeys =>
    rw [StringInstances.invoke_iff here.live (p := .done c.base.ownPropertyKeys) (here.methods .ownKeys True.intro)] at run
    obtain ⟨same,eq⟩ := ArrayInstances.done_iff.mp run
    exact justified (h := h) (f := f) (t := t) facts (m := .ownKeys) ⟨same,Except.ok.inj eq⟩
  | own k =>
    obtain ⟨same,eq⟩ := (here.own k _ _).mp run
    exact justified (h := h) (f := f) (t := t) facts (m := .own k) ⟨same,Except.ok.inj eq⟩
  | defineOwn k d =>
    rw [StringInstances.invoke_iff here.live (p := saveChange t c (c.base.defineOwnProperty k d))
      (here.methods (.defineOwn k d) True.intro),ArrayInstances.save_iff here.live] at run
    exact justified (h := h) (f := f) (t := t) facts (m := .defineOwn k d) (Except.ok.inj run.2)
  | delete k =>
    rw [StringInstances.invoke_iff here.live (p := saveChange t c (c.base.delete k))
      (here.methods (.delete k) True.intro),ArrayInstances.save_iff here.live] at run
    exact justified (h := h) (f := f) (t := t) facts (m := .delete k) (Except.ok.inj run.2)
  | has k =>
    refine justified (h := h) (f := f) (t := t) facts (m := .has k) ?_
    intro prop found
    exact Except.ok.inj (((Inherited.Path.hit here found).has _ _).mp run).2
  | get k recv | set k _ recv =>
    refine ⟨⟨rfl,?_⟩,True.intro⟩
    intro j p mem
    by_cases same : k = j
    · subst j
      obtain ⟨fixed,b,found,allowed⟩ := facts.stable _ _ mem
      first
      | simpa [respectsProperty] using get_allowed here run fixed found allowed
      | simpa [respectsProperty] using set_allowed here run fixed found allowed
    simp [respectsProperty,same]

end Ecma262.Runtime.ProxyReentry
