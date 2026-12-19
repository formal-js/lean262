module

public import Ecma262.RegExp.Reader.Escape.Periodic.Period

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic
open Grammar

/-- Comparing the word is sufficient only after checking capture
counts and names. Reparse in the original flags and Annex B mode. -/
def Same (slots : Slots) (ps : List Nat) (new : Node) : Prop :=
  expanded slots.annexB ps.length new = some ps ∧
  countLeftCapturingParensWithin slots.pattern = countLeftCapturingParensWithin new ∧
  captureNames slots.pattern = captureNames new

instance (slots : Slots) (ps : List Nat) (new : Node) : Decidable (Same slots ps new) := by
  unfold Same; infer_instance

def Certified (slots : Slots) (s : JSString) : Prop :=
  Ready slots ∧ Escape.literal s slots.flags ∧
  ∃ ps, plain slots.annexB slots.pattern = some ps ∧
    ∃ new, Escape.parses slots s new ∧ Same slots ps new

variable {slots : Slots} {s : JSString}

theorem Certified.sound (ok : Certified slots s) : EscapePattern slots s := by
  obtain ⟨ready,lexical,ps,old,new,parsed,rewritten,count,names⟩ := ok
  obtain ⟨fn,compiled⟩ := ready.compiled
  obtain ⟨ns,named⟩ := ready.named
  refine ⟨ready.flags,ready.parsed,lexical,new,parsed,⟨fn,compiled,?_⟩,ns,named,names.symm.trans named⟩
  rw [← sameRecord slots new count,← equivalent _ old rewritten]
  exact compiled

def certify (slots : Slots) (s : JSString) (budget : Nat) : Decidable (Certified slots s) :=
  match source : plain slots.annexB slots.pattern with
  | none => .isFalse (fun ⟨_,_,_,yes,_⟩ => by rw [source] at yes; contradiction)
  | some ps =>
    match ready slots budget with
    | .isFalse no => .isFalse (fun ok => no ok.1)
    | .isTrue ok =>
      match literal s slots.flags budget with
      | .isFalse no => .isFalse (fun ok => no ok.2.1)
      | .isTrue lexical =>
        match matching slots s (fun t => decide (Same slots ps t)) budget with
        | .found t parsed => .isTrue ⟨ok,lexical,ps,source,t,parsed.1,of_decide_eq_true parsed.2⟩
        | .absent no => .isFalse (by
          rintro ⟨_,_,xs,old,t,parsed,same⟩
          cases Option.some.inj (source.symm.trans old)
          exact no ⟨t,parsed,decide_eq_true same⟩)

def propose (slots : Slots) : Option JSString → Option JSString
  | some prior => some prior
  | none => (plain slots.annexB slots.pattern).bind compact

def fallback (slots : Slots) (budget : Nat) (prior : Option JSString := none) :
    Option {s : JSString // EscapePattern slots s} :=
  match propose slots prior with
  | none => none
  | some text =>
    match certify slots text budget with
    | .isTrue proof => some ⟨text,proof.sound⟩
    | .isFalse _ => none

theorem fallback_iff (budget : Nat) (prior : Option JSString) :
    (fallback slots budget prior).map Subtype.val = some s ↔
      propose slots prior = some s ∧ Certified slots s := by
  unfold fallback
  split
  · rename_i missing; simp [missing]
  · rename_i candidate eq
    split
    · rename_i ok _
      simp [eq]; rintro rfl; exact ok
    · rename_i no _
      simp [eq]; rintro rfl; exact no

end Ecma262.RegExp.Reader.Respell.Periodic
