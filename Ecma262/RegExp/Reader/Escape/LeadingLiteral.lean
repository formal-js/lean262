module

public import Ecma262.Grammar.TriviaAudit.Reads
public import Ecma262.RegExp.Reader.Escape.Periodic.Display
public import Ecma262.RegExp.Reader.Escape.Mixed.Certified

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leading
open Grammar Respell
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Raw UTF-16, without a scalar-value conversion or surrogate repair. -/
def source (u : Unit16) : JSString := ⟨[92,u], by exact (show 2 < 2^53 by decide)⟩
abbrev Admissible (u : Unit16) := u.val ∉ [10,13,8232,8233]

theorem points (u : Unit16) : UTF16.stringToCodePoints (source u) = [92,UTF16.single u] := by
  rw [UTF16.stringToCodePoints, source, UTF16.scan, dite_eq_right
    (fun h => (show ¬UTF16.lead 92 by decide) h.1)]
  rfl

theorem literal {u : Unit16} {flags : JSString} (ok : Admissible u) (v : validFlags flags = true) :
    Escape.literal (source u) flags := by
  apply Printable.lexical _ v
  rw [points]
  exact ⟨_,[],rfl,.escaped _ ok,.nil⟩

open TriviaAudit in
private theorem one {p : CodePoint} {rest tail : Source}
    (h : lexical {} .SourceCharacter (p :: tail) rest) : rest = tail := by
  have d := (singleton (show productions {} .SourceCharacter = [⟨[],[.char .any],.always⟩] from rfl)).mp h
  obtain ⟨d⟩ := d
  cases d with
  | char _ next =>
    generalize e : input rest = x at next
    cases next
    exact Notation.input_inj e

private theorem consume {nt : NT} {p : CodePoint} {rest tail : Source}
    (ex : List (List Nat)) (row : productions {} nt = [⟨[],[.call .SourceCharacter []],.exclude ex⟩])
    (h : lexical {} nt (p :: tail) rest) : rest = tail ∧ [p.val] ∉ ex := by
  obtain ⟨r,part,mem,eq,_,sub,check⟩ := Notation.alternative_iff.mp h
  rw [row] at mem
  cases List.mem_singleton.mp mem
  have same := one (p := p) (tail := tail) (rest := rest) sub
  subst rest
  have e : part = input [p] := List.append_cancel_right eq.symm
  rw [e] at check
  exact ⟨rfl,by simpa [Condition.holds,spelling,input] using check⟩

open TriviaAudit in
theorem nonTerminator {u : Unit16} {flags : JSString} (ok : Escape.literal (source u) flags) :
    Admissible u := by
  obtain ⟨d,_,_⟩ := ok
  rw [points] at d
  let tail := 47 :: UTF16.stringToCodePoints flags
  have lit : lexical {} .RegularExpressionLiteral (47 :: 92 :: UTF16.single u :: tail) [] := ⟨d⟩
  have row := (singleton (show productions {} .RegularExpressionLiteral = rulesRegularExpressionLiteral from rfl)).mp lit
  obtain ⟨_,start,more⟩ := (seq _).mp row
  cases (List.cons.inj ((fixed [47]).mp start)).2
  obtain ⟨_,body,_⟩ := (seq _).mp more
  have first := (singleton (show productions {} .RegularExpressionBody = rulesRegularExpressionBody from rfl)).mp body
  obtain ⟨stop,leading,_⟩ := (seq _).mp first
  obtain ⟨r,part,mem,eq,_,read,check⟩ := Notation.alternative_iff.mp leading
  change r ∈ rulesRegularExpressionFirstChar at mem
  simp only [rulesRegularExpressionFirstChar,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · have a := consume (nt := .RegularExpressionNonTerminator) (p := 92) (rest := stop)
      (tail := UTF16.single u :: tail) [[10],[13],[8232],[8233]] rfl read
    rw [a.1] at eq
    have e : part = input [92] := List.append_cancel_right eq.symm
    rw [e] at check
    contradiction
  · have sub := (singleton (show productions {} .RegularExpressionBackslashSequence =
        rulesRegularExpressionBackslashSequence from rfl)).mp
        (show lexical {} .RegularExpressionBackslashSequence (92 :: UTF16.single u :: tail) stop from read)
    obtain ⟨_,back,non⟩ := (seq _).mp sub
    cases (List.cons.inj ((fixed [92]).mp back)).2
    simpa [Admissible,UTF16.single] using (consume (nt := .RegularExpressionNonTerminator) [[10],[13],[8232],[8233]] rfl non).2
  · have sub := (singleton (show productions {} .RegularExpressionClass = rulesRegularExpressionClass from rfl)).mp
      (show lexical {} .RegularExpressionClass (92 :: UTF16.single u :: tail) stop from read)
    obtain ⟨_,openClass,_⟩ := (seq _).mp sub
    exact (show (92 : CodePoint) ≠ 91 by decide).elim (List.cons.inj ((fixed [91]).mp openClass)).1

variable {slots : Slots} {u : Unit16}

/-- The specification permits the unchanged spelling exactly here.
Other equivalent, consistently chosen spellings are not ruled out. -/
theorem permitted (eq : slots.source = source u) :
    EscapePattern slots slots.source ↔ Ready slots ∧ Admissible u := by
  rw [input_iff,eq]
  exact ⟨fun h => ⟨h.1,nonTerminator h.2⟩,fun h => ⟨h.1,literal h.2 h.1.flags⟩⟩

/-- The actual reader tries the input spelling first. This theorem is
about that choice, including the cache check and both fallback paths. -/
theorem unchanged (eq : slots.source = source u) (budget : Nat) (prior : Option JSString) :
    (display slots budget prior).map Subtype.val = some slots.source ↔
      Ready slots ∧ Admissible u ∧ (prior = none ∨ prior = some slots.source) := by
  constructor
  · intro found
    have pass : EscapePattern slots slots.source := by
      cases h : display slots budget prior with
      | none => rw [h] at found; contradiction
      | some proof =>
        rw [h] at found
        rw [← Option.some.inj found]; exact proof.property
    obtain ⟨ready,ok⟩ := (permitted eq).mp pass
    refine ⟨ready,ok,?_⟩
    cases prior with
    | none => exact .inl rfl
    | some old => exact .inr (congrArg some (display_stable slots budget old found).symm)
  · rintro ⟨ready,ok,cache⟩
    have lexical := ((permitted eq).mpr ⟨ready,ok⟩).2.2.1
    have fresh := display_iff.mpr (.inl (displayOrCompact_of_display (Mixed.pick_first ready lexical budget)))
    rcases cache with rfl|rfl
    · exact fresh
    · exact display_reuse fresh

end Ecma262.RegExp.Reader.Leading
