module

public import Ecma262.Grammar.Notation.Alphabet
public import Ecma262.Grammar.Notation.Children
public import Ecma262.Grammar.Notation.ContextFree
public import Ecma262.Grammar.Notation.Exclusions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Notation

/-- Explicit empty alternatives, before desugaring any optional
symbols. TimeSeparator alone has a grammatical parameter guard. -/
def emptyRules : List NT :=
  [.RegularExpressionChars,.RegularExpressionClassChars,.RegularExpressionFlags,
   .FormalParameters,.Alternative,.RegularExpressionModifiers,.ClassContents,.ClassString]

def printedEmpty (nt : NT) (r : Rule) : Bool :=
  if r.rhs.isEmpty then
    match r.check with
    | .always =>
      (emptyRules.contains nt && r.conditions.isEmpty) ||
      (nt == .TimeSeparator && r.conditions == [(.Extended,false)])
    | _ => false
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem empty_certificate :
    (List.range (NT.ClassControlLetter.ctorIdx+1)).all (fun i =>
      let nt := NT.ofNat i
      (variants nt).all (printedEmpty nt)) = true := by decide +kernel

/-- Determine the complete list of generated empty productions,
including in configurations which enable the Annex B extensions. -/
theorem empty_rules (c : Config) (nt : NT) (guards : List (Param × Bool)) (chk : Condition) :
    ⟨guards,[],chk⟩ ∈ productions c nt ↔
      chk = .always ∧ ((nt ∈ emptyRules ∧ guards = []) ∨
        (nt = .TimeSeparator ∧ guards = [(.Extended,false)])) := by
  constructor
  · intro mem
    have len : nt.ctorIdx < NT.ClassControlLetter.ctorIdx + 1 := by cases nt <;> decide
    have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
    have all := List.all_eq_true.mp empty_certificate _ (List.mem_range.mpr len)
    rw [eq] at all
    have ok := List.all_eq_true.mp all _ (variant mem)
    cases chk <;> simp [printedEmpty] at ok
    exact ⟨rfl,ok⟩
  · rintro ⟨rfl,(⟨mem,rfl⟩|⟨rfl,rfl⟩)⟩
    · simp only [emptyRules,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact .head _
    · exact .tail _ (.head _)

theorem empty_derivation (c : Config) (ρ : Env) (nt : NT) (args : List Argument)
    (ts : Stream) (available : nt ∈ emptyRules ∨
      nt = .TimeSeparator ∧ bindArgs c ρ args .Extended = false) :
    Derives c ρ [.call nt args] ts ts := by
  rcases available with mem|⟨rfl,off⟩
  · have rule := (empty_rules c nt [] .always).mpr ⟨rfl,.inl ⟨mem,rfl⟩⟩
    exact ⟨.call (part := []) rule (by simp) .done rfl .done⟩
  · have rule := (empty_rules c .TimeSeparator [(.Extended,false)] .always).mpr
      ⟨rfl,.inr ⟨rfl,rfl⟩⟩
    exact ⟨.call (part := []) rule (by simp [off]) .done rfl .done⟩

end Ecma262.Grammar.Notation
