module

public import Ecma262.Runtime.InvariantAudit.Bodies

@[expose] public section

namespace Ecma262.Runtime.InvariantAudit
open Invariants
set_option maxRecDepth 4096

variable {P : ObjectId → Prop} {h h' : Heap} {o : ObjectId} {c : Cell} {a b : Ordinary}
  {k : Key} {p : Property} {d : Descriptor}

set_option maxHeartbeats 2400000 in
/-- Soundness by simultaneous induction on program runs and their
command executions. The induction hypothesis at an invocation is the
actual run of its body, including any nested calls. -/
theorem sound {δ : Dispatch} (ordinary : Implements δ) {p : Program α}
    {out : Outcome α} (run : Runs δ h p h' out) :
    ∀ Q, Cert P Q h p → Q h' out := by
  induction run using Runs.rec
    (motive_2 := fun {_ _} _ _ _ _ _ _ => True)
    (motive_3 := fun {_} _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun {_} h op h' r _ => Ready P h op → Response P h h' op r)
  all_goals first | exact True.intro | exact fun _ => True.intro | exact fun _ _ => True.intro | exact fun impossible => False.elim impossible | skip
  case saveGenerator => intro Q cert;cases cert
  case startAsync => intro Q cert;cases cert
  case loop => intro Q cert;cases cert
  case done =>
    intro Q cert
    cases cert
    assumption
  case step ih next =>
    intro Q cert
    cases cert with
    | step ready tail => exact next _ (tail _ _ (ih ready))
  case write => exact ⟨rfl,rfl⟩
  case invoke found definition _ ih ready =>
    obtain ⟨plain,mem,valid,localOK⟩ := ready
    rw [ordinary _ _ _ (plain _ _ found mem).1] at definition
    exact ⟨_,found,ih _ (cert_body plain mem found valid localOK definition)⟩

variable {δ : Dispatch} {m : Method α} {out : Outcome α}

theorem exposed (ordinary : Implements δ) (ok : Region P h) (mem : P o)
    (live : h.objects o = some c) (safe : valid m) (scope : Local P m)
    (run : Runs δ h (exposeThrow r (invoke o m)) h' out) :
    Result P h o c m h' out := by
  apply sound (P := P) ordinary run
  apply Cert.invoke ok mem safe scope
  intro t f final x move ans
  rw [live] at f
  cases f
  exact .done ⟨move,x,rfl,ans⟩

theorem report (ordinary : Implements δ) (ok : Region P h) (mem : P o)
    (live : h.objects o = some c) {x : α} (read : ordinaryBody o c m = some (.done x)) (y : α) :
    reports δ h o m y ↔ x = y := by
  have body := (ordinary h.contexts o c (ok _ _ live mem).1 m).trans read
  constructor
  · rintro ⟨_,run⟩
    cases run with
    | step cmd done =>
      cases done
      cases cmd with
      | invoke found method result =>
        rw [live] at found
        cases found
        rw [body] at method
        cases method
        cases result
        rfl
  rintro rfl
  exact ⟨h,.step (.invoke live body .done) .done⟩

theorem observable (ordinary : Implements δ) (ok : Region P h) (mem : P o)
    (live : h.objects o = some c) (k : Key) :
    observableOwn δ h o k ↔ (c.base.own k).isSome = true := by
  unfold observableOwn
  simp only [report (m := .own k) (x := c.base.own k) ordinary ok mem live rfl,Option.isSome_iff_exists]

theorem absent_iff (ordinary : Implements δ) (ok : Region P h) (mem : P o)
    (live : h.objects o = some c) (k : Key) :
    absent δ h o k ↔ c.base.own k = none := by
  unfold absent
  rw [report (x := c.base.own k) ordinary ok mem live rfl,observable ordinary ok mem live]
  cases c.base.own k <;> simp

theorem reports_live (miss : reports δ h o m x) : ∃ t, h.objects o = some t := by
  obtain ⟨_,run⟩ := miss
  cases run with
  | step cmd _ =>
    cases cmd with
    | invoke found _ _ => exact ⟨_,found⟩

end Ecma262.Runtime.InvariantAudit
