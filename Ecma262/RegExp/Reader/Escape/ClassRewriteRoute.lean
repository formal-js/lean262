module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteIsolate

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay EscapedRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

open EscapedRewrite.Classes

/-- The UnicodeMode guard is propagated down ordinary classes. Unicode
set characters always invoke CharacterEscape[+UnicodeMode] directly. -/
def needs : NT → Bool
  | .CharacterClass | .ClassContents | .NonemptyClassRanges | .NonemptyClassRangesNoDash
  | .ClassAtom | .ClassAtomNoDash => true
  | _ => false

def ready (u : Bool) (nt : NT) : Bool :=
  (structural nt || nt == .ClassAtomNoDash || nt == .ClassSetCharacter || nt == .CharacterClassEscape) &&
  (!needs nt || u)

def enabled (u : Bool) : Atom → Bool
  | .chars _ => true
  | .call n a | .opt (.call n a) => ready (bindArgs {} (fun _ => u) a .UnicodeMode) n
  | .look v as => safeAtom (.look v as)
  | _ => false

private theorem step (u : Bool) :
    (productions {} nt).all (fun r =>
      !structural nt || !ready u nt ||
      (r.rhs.all (enabled u) && !guardCase nt r &&
       match r.check with | .always => true | _ => false)) = true := by
  by_cases t : structural nt = true
  · unfold structural at t;split at t <;> try contradiction
    all_goals cases u <;> rfl
  simp [List.all_eq_true,t]

theorem branch (act : structural nt = true) (mem : r ∈ productions {} nt)
    (yes : ready (ρ .UnicodeMode) nt = true) :
    r.rhs.all (enabled (ρ .UnicodeMode)) = true ∧ r.check = .always ∧
    ∀ s, targets (kind nt) s ≠ [] → follows (targets (kind nt) s) r.rhs s = true := by
  have h := List.all_eq_true.mp (step (nt:=nt) (ρ .UnicodeMode)) r mem
  simp only [act,yes,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true'] at h
  refine ⟨h.1.1,?_,?_⟩
  · have g := h.2;split at g <;> first | contradiction | assumption
  intro s non
  have known : kind nt ≠ .other := by
    unfold structural at act;split at act <;> first | contradiction | exact fun h => by contradiction
  have h' := List.all_eq_true.mp (table known s) r mem
  rw [correct,Bool.or_eq_true,Bool.or_eq_true] at h'
  rcases h' with (bad|bad)|ok
  · exact (non (List.isEmpty_iff.mp bad)).elim
  · rw [h.1.2] at bad;contradiction
  exact ok

theorem called (h : enabled (ρ .UnicodeMode) (.call nt args)) :
    ready (bindArgs c ρ args .UnicodeMode) nt = true := by
  have eq : bindArgs c ρ args .UnicodeMode =
      bindArgs {} (fun _ => ρ .UnicodeMode) args .UnicodeMode := by unfold bindArgs;split <;> rfl
  rw [eq]; exact h

theorem known {u : Bool} (h : ready u nt = true) : role nt ≠ .unknown := by
  have a := (Bool.and_eq_true_iff.mp h).1
  simp only [Bool.or_eq_true,beq_iff_eq] at a
  rcases a with ((h | rfl) | rfl) | rfl <;> try decide
  unfold structural at h;split at h <;> first | contradiction | decide

theorem leaf {e : Env} (h : ready (e .UnicodeMode) nt = true)
    (no : ¬ structural nt = true) : Special nt e ∨ nt = .CharacterClassEscape := by
  simp only [ready,no,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at h
  obtain ⟨((bad|rfl)|rfl)|rfl,mode⟩ := h
  · contradiction
  · exact .inl (.inl ⟨rfl,by simpa [needs] using mode⟩)
  · exact .inl (.inr rfl)
  exact .inr rfl

def Tracks (body : List Atom) (ts us : Grammar.Stream) :=
  ∀ s out, follows out body s = true → ∃ t ∈ out, Moves s ts us t

def Across (nt : NT) (ts us : Grammar.Stream) :=
  ∀ s, targets (kind nt) s ≠ [] → ∃ t ∈ targets (kind nt) s, Moves s ts us t

theorem Tracks.call (a : Across nt ts us) {bs ds}
    (b : Tracks body bs ds) : Tracks (.call nt args :: body) (ts ++ bs) (us ++ ds) := by
  intro s out approved
  obtain ⟨has,tail⟩ := Bool.and_eq_true_iff.mp approved
  obtain ⟨t,mem,m⟩ := a s (by intro h; rw [h] at has;contradiction)
  obtain ⟨u,ok,n⟩ := b t out (List.all_eq_true.mp tail _ mem)
  exact ⟨u,ok,m.join n⟩

theorem Across.keep (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ [.call nt args] (part ++ rest) rest)
    (clean : NoBreak (spelling part)) : Across nt part part := by
  intro s has
  have allow : follows (targets (kind nt) s) [.call nt args] s = true := by
    simp [follows,has,List.all_eq_true]
  rw [← List.append_cancel_right d.forest_span] at clean ⊢
  have done := Classes.sound main d allow clean
  exact ⟨_,done.2,.keep ⟨done.1,rfl⟩⟩

theorem Across.line {p : CodePoint} {e : Env} (tag : Special nt e)
    (h : p.val ∈ [10,13,8232,8233]) : Across nt (input [p]) (input (chunk p)) := by
  have ok : trigger p := .tail _ h
  have no : p.val ≠ 47 := by simp at h;omega
  intro s has
  rcases tag with ⟨rfl,_⟩|rfl <;> cases s <;> first | contradiction |
    exact ⟨.inside,.head _,.change (b := true) ok (fun _ => no)⟩ |
    exact ⟨.outside,.tail _ (.head _),.change (b := false) ok (fun _ => no)⟩

end Ecma262.RegExp.Reader.ClassRewrite
