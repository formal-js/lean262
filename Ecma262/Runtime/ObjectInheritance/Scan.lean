module

public import Ecma262.Runtime.InvariantAudit.Prototypes

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectInheritance
open Invariants Invariants.Prototypes
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r : Realm} {h f : Heap} {o : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {parent : Option ObjectId}
local notation "δ" => ecmaDispatch r opts host policy

/-- Stop at identity, even before testing for an overriding reader.
No hypothesis on what follows the first identical object is needed. -/
inductive Scan (host : Host) (h : Heap) (o : ObjectId) : Option ObjectId → Bool → Prop
  | root : Scan host h o none false
  | hit {c : Cell} (live : h.objects o = some c) : Scan host h o (some o) true
  | boundary {i : ObjectId} {c : Cell} (live : h.objects i = some c) (different : i ≠ o)
      (override : ¬ordinaryReader host i c) : Scan host h o (some i) false
  | more {i : ObjectId} {c : Cell} (live : h.objects i = some c) (different : i ≠ o)
      (reader : ordinaryReader host i c) (tail : Scan host h o c.base.prototype b) :
      Scan host h o (some i) b

theorem Scan.realize (trace : Scan host h o parent b) :
    Runs δ h (search o parent) f out ↔ f = h ∧ out = .ok b := by
  induction trace with
  | root => exact constant
  | @hit cell live =>
    by_cases q : ordinaryReader host o cell
    · rw [route_iff live ((routed _ _ _ _).1 q),walk q,ite_eq_left rfl]
      exact constant
    · rw [route_iff live ((routed _ _ _ _).2 q),stopAt,decide_eq_true rfl]
      exact constant
  | boundary live diff over =>
    rw [route_iff live ((routed _ _ _ _).2 over),stopAt,decide_eq_false diff]
    exact constant
  | more live diff reader _ ih =>
    rw [route_iff live ((routed _ _ _ _).1 reader),walk reader,ite_eq_right diff]
    exact ih

def answer (host : Host) (o : ObjectId) (parent : Option ObjectId)
    (h f : Heap) (out : Outcome Bool) :=
  ∃ b, Scan host h o parent b ∧ f = h ∧ out = .ok b

/-- A typed inversion predicate for just the cycle-probe command. -/
private def response (host : Host) : {α : Type} → Command α → Heap → Heap → Outcome α → Prop
  | _, .invoke i (.protoCycle o) => answer host o (some i)
  | _, _ => fun _ _ _ => True

private inductive Query (host : Host) :
    {α : Type} → Program α → (Heap → Heap → Outcome α → Prop) → Prop
  | probe (i o : ObjectId) :
    Query host (.step (.invoke i (.protoCycle o)) Program.endWith) (answer host o (some i))

private theorem extract {p : Program α} {out : Outcome α} (steps : Runs δ h p f out) :
    ∀ Q, Query host p Q → Q h f out := by
  induction steps using Runs.rec
    (motive_2 := fun {_ _} _ _ _ _ _ _ => True)
    (motive_3 := fun {_} _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun {_} h op f out _ => response host op h f out)
  all_goals first | exact True.intro | exact fun _ => True.intro | exact fun _ _ => True.intro | skip
  case saveGenerator => intro Q cert; cases cert
  case startAsync => intro Q cert; cases cert
  case loop => intro Q cert; cases cert
  case done => intro Q cert; cases cert
  case step cmd tail ih _ =>
    intro Q cert
    cases cert
    cases tail
    exact ih
  case invoke live route body ih =>
    rename_i cell i α m prog start last ans
    cases m <;> try exact True.intro
    rename_i target
    change answer host target (some i) start last ans
    have routes := routed (r := r) (opts := opts) (host := host) (sort := policy)
      start.contexts i target cell
    by_cases reader : ordinaryReader host i cell
    · rw [routes.1 reader,walk reader] at route
      cases Option.some.inj route
      by_cases same : i = target
      · subst i
        rw [ite_eq_left rfl] at body
        exact ⟨true,.hit live,constant.mp body⟩
      · rw [ite_eq_right same] at body ih
        cases eq : cell.base.prototype with
        | none =>
          rw [eq] at body
          exact ⟨false,.more live same reader (eq.symm ▸ Scan.root),constant.mp body⟩
        | some j =>
          rw [eq] at ih
          obtain ⟨b,scan,done⟩ := ih _ (.probe j target)
          exact ⟨b,.more live same reader (eq.symm ▸ scan),done⟩
    · rw [routes.2 reader] at route
      cases Option.some.inj route
      by_cases same : i = target
      · subst i
        rw [stopAt,decide_eq_true rfl] at body
        exact ⟨true,.hit live,constant.mp body⟩
      · rw [stopAt,decide_eq_false same] at body
        exact ⟨false,.boundary live same reader,constant.mp body⟩

theorem probe_iff :
    Runs δ h (search o parent) f out ↔ answer host o parent h f out := by
  constructor
  · intro steps
    cases parent with
    | none => exact ⟨_,.root,constant.mp steps⟩
    | some i => exact extract steps _ (.probe i o)
  · rintro ⟨b,trace,result⟩
    exact trace.realize.mpr result

end Ecma262.Runtime.ObjectInheritance
