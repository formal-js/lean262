module

public import Ecma262.Runtime.ProxyReentry.Path
public import Ecma262.Runtime.InvariantAudit.Answers

@[expose] public section

namespace Ecma262.Runtime.ProxyReentry
open ReferenceRecords ProxyAudit
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Invariants InvariantAudit
variable {act : Response} {h i f : Heap} {s : Invariants.History} {a : Trap} {t u : ObjectId}
  {v : Value} {k j : Key} {old : Option Property} {p b : Property} {m : Method α} {x : α}

/-- Structural consequences of learning observations. These do not
assume that the observed object implements ordinary internal methods. -/
structure Coherent (s : Invariants.History) : Prop where
  frozen : ∀ k p, (k,p) ∈ s.stable → p.configurable = false
  excluded : ∀ k, s.excluded k = true → s.closed = true
  proto : ∀ obj, s.prototype = some obj → s.closed = true

theorem initial : Coherent {} := by constructor <;> simp

theorem Coherent.learn (c : Coherent s) (m : Method α) (x : α) : Coherent (s.learn m x) := by
  cases m <;> try exact c
  case getProto =>
    simp only [Invariants.History.learn];split
    · exact ⟨c.frozen,c.excluded,fun _ _ => by assumption⟩
    exact c
  case extensible | prevent =>
    cases x <;> first | exact c | exact ⟨c.frozen,fun _ _ => rfl,fun _ _ => rfl⟩
  case own =>
    cases x with
    | none =>
      simp only [Invariants.History.learn]; split
      · exact ⟨c.frozen,fun _ _ => by assumption,c.proto⟩
      exact c
    | some q =>
      simp only [Invariants.History.learn]; split
      · exact c
      refine ⟨?_,c.excluded,c.proto⟩
      intro j a mem
      rcases List.mem_cons.mp mem with he|earlier
      · cases he;exact Bool.eq_false_iff.mpr (by assumption)
      exact c.frozen _ _ earlier
  case ownKeys =>
    simp only [Invariants.History.learn]; split
    · exact ⟨c.frozen,fun _ _ => by assumption,c.proto⟩
    exact c

/-- A normal answer agrees with all earlier commitments at this identity.
The target may be exotic, with arbitrary effects in its queries. -/
structure Fits (s : Invariants.History) (m : Method α) (x : α) : Prop where
  normal : s.normalOK m x = true
  stable : ∀ k p, (k,p) ∈ s.stable → respectsProperty k p m x = true

theorem fits_iff (ess : essential m = true) :
    Fits s m x ↔ s.accepts m (.ok x) = true := by
  simp only [Invariants.History.accepts,ess,Bool.true_and,Bool.and_eq_true,List.all_eq_true,
    Prod.forall]
  exact ⟨fun ok => ⟨ok.normal,ok.stable⟩,fun ok => ⟨ok.1,ok.2⟩⟩

def prototype {α : Type} (s : Invariants.History) : Method α → α → Prop
  | .getProto, value => ∀ obj, s.prototype = some obj → obj = value
  | _,_ => True

/-- The only assumptions on the actions of a normal trace concern
answers from the saved target. No restrictions on the user code in
lookup, the trap call or conversions. Forwarding gets its answer
from the target. A prototype validation query additionally needs
the target's stable-prototype recommendation. -/
def compatible {α : Type} (s : Invariants.History) : Phase α → α → Prop
  | .forward _ m, value => Fits s m value
  | .query _ m, value => Fits s m value ∧ prototype s m value
  | _,_ => True

def respects (s : Invariants.History) (e : Event) : Prop :=
  ∀ x, e.answer = .ok x → compatible s e.phase x

def bounded (s : Invariants.History) (act : Response) : Response :=
  fun op h f out => act op h f out ∧ ∀ x, out = .ok x → compatible s op x

theorem bound {plan : Order α} {out : Outcome α} {xs : List Event}
    (path : Path act plan h f out xs) (facts : ∀ e ∈ xs, respects s e) :
    eval (bounded s act) plan h f out :=
  path_iff.mpr ⟨xs,path.replay (fun _ mem => ⟨path.events _ mem,facts _ mem⟩)⟩

theorem ask {op : Phase α} (ok : eval (bounded s act) (.op op) h f (.ok x)) :
    compatible s op x := ok.2 x rfl

theorem read {next : β → Order α} {plan : Order β}
    (ok : eval act (.seq plan next) h f (.ok x)) :
    ∃ i y, eval act plan h i (.ok y) ∧ eval act (next y) i f (.ok x) := followed_ok.mp ok

theorem finish {y : α} (ok : eval act (.ret y) h f (.ok x)) : x = y :=
  Except.ok.inj ok.2

theorem impossible (no : eval act .reject h f (.ok x)) : False := by
  have bad := no.2
  contradiction

theorem checked {test : Prop} [Decidable test] {y : α}
    (ok : eval act (guard test y) h f (.ok x)) : test ∧ x = y := by
  unfold guard at ok
  split at ok
  · exact ⟨by assumption,finish ok⟩
  exact (impossible ok).elim

theorem Fits.lock (result : Fits s (.own k) old) (mem : (k,p) ∈ s.stable) :
    ∃ b, old = some b ∧ Descriptor.allowed p b = true := by
  have valid := result.stable _ _ mem
  cases old <;> simp [respectsProperty] at valid ⊢; exact valid

theorem Fits.closed (result : Fits s .extensible ext) (closed : s.closed = true) :
    ext = false := by
  simpa [Invariants.History.normalOK,closed] using result.normal

theorem Fits.miss (result : Fits s (.own k) old) (missing : s.excluded k = true) :
    old = none := by
  simpa [Invariants.History.normalOK,missing] using result.normal

end Ecma262.Runtime.ProxyReentry
