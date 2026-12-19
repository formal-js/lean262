module

public import Ecma262.Grammar.PatternParameters

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.PatternSyntaxAudit.Unicode
open Grammar Grammar.PatternParameters PatternGrammar PatternGrammar.Priority

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {a b : Bool} {named : Bool} {count : Nat} {nt : NT} {r : Rule}

/-- The ordinary Pattern productions and the lexical grammar they refer
to. The larger ECMAScript grammar also contains web-only comment and
statement productions, so equality of the whole grammar is not required. -/
def regular (nt : NT) : Bool :=
  decide (NT.Pattern.ctorIdx ≤ nt.ctorIdx ∧ nt.ctorIdx ≤ NT.ClassSetReservedPunctuator.ctorIdx) ||
  [NT.AsciiLetter,.CodePoint,.DecimalDigit,.DecimalDigits,.Hex4Digits,.HexDigit,
    .HexDigits,.HexEscapeSequence,.IdentifierPartChar,.IdentifierStartChar,.NonZeroDigit,
    .NumericLiteralSeparator,.SourceCharacter,.UnicodeIDContinue,.UnicodeIDStart].contains nt

def localAtom : Atom → Bool
  | .call nt _ => regular nt
  | .opt z => localAtom z
  | .token .. => false
  | _ => true

abbrev cfg (annex named : Bool) (count : Nat) := config annex true named count

theorem table (h : regular nt) :
    productions (cfg a named count) nt = productions (cfg b named count) nt := by
  cases nt <;> first | rfl | contradiction | cases a <;> cases b <;> rfl

private theorem certificate (a named : Bool) (count : Nat) :
    symbols.all (fun n => !regular n || (productions (cfg a named count) n).all
      (fun row => row.rhs.all localAtom)) = true := by
  cases a <;> rfl

theorem closed (h : regular nt) (rule : r ∈ productions (cfg a named count) nt) :
    r.rhs.all localAtom := by
  have ok := List.all_eq_true.mp (certificate a named count) _ (all_symbols nt)
  simp only [h,Bool.not_true,Bool.false_or] at ok
  exact List.all_eq_true.mp ok _ rule

theorem priority (a b named : Bool) (count : Nat) (nt : NT) :
    orderedChoice (cfg a named count) nt = orderedChoice (cfg b named count) nt := by
  simp [orderedChoice,cfg,config]

theorem check (a b named : Bool) (count : Nat) (k : Condition) (word : List Nat) :
    k.holds (cfg a named count) word = k.holds (cfg b named count) word := by
  cases k <;> rfl

/-- Keep the exact parse forest and every nested priority obligation.
The predicate on priority requests may be arbitrary, including the
recursive competitor semantics used in ParsePattern. -/
theorem transport (b : Bool) (P : Request → Prop)
    (d : Derivation (cfg a named count) (productions (cfg a named count)) env body src rest)
    (safe : body.all localAtom) :
    ∃ e : Derivation (cfg b named count) (productions (cfg b named count)) env body src rest,
      e.forest = d.forest ∧ (obeys P e ↔ obeys P d) := by
  induction d with
  | done => exact ⟨.done,rfl,Iff.rfl⟩
  | chars h _ ih =>
    obtain ⟨e,eq,ok⟩ := ih (Bool.and_eq_true_iff.mp safe).2
    exact ⟨.chars h e,by simp [Derivation.forest,eq],ok⟩
  | word h _ ih =>
    obtain ⟨e,eq,ok⟩ := ih (Bool.and_eq_true_iff.mp safe).2
    exact ⟨.word h e,by simp [Derivation.forest,eq],ok⟩
  | char h _ ih =>
    obtain ⟨e,eq,ok⟩ := ih (Bool.and_eq_true_iff.mp safe).2
    exact ⟨.char h e,by simp [Derivation.forest,eq],ok⟩
  | noLT h _ ih =>
    obtain ⟨e,eq,ok⟩ := ih (Bool.and_eq_true_iff.mp safe).2
    exact ⟨.noLT h e,eq,ok⟩
  | look h _ ih =>
    obtain ⟨e,eq,ok⟩ := ih (Bool.and_eq_true_iff.mp safe).2
    exact ⟨.look h e,eq,ok⟩
  | skip _ ih =>
    obtain ⟨e,eq,ok⟩ := ih (Bool.and_eq_true_iff.mp safe).2
    exact ⟨.skip e,eq,ok⟩
  | take _ ih =>
    obtain ⟨e,eq,ok⟩ := ih safe
    exact ⟨.take e,eq,ok⟩
  | @call nt r env args part ts body rest mem enabled sub valid next left right =>
    have here : regular nt := (Bool.and_eq_true_iff.mp safe).1
    obtain ⟨e,eq,ok⟩ := left (closed here mem)
    obtain ⟨f,eq',ok'⟩ := right (Bool.and_eq_true_iff.mp safe).2
    have other := mem
    rw [table (b := b) here] at other
    rw [check a b] at valid
    refine ⟨.call other enabled e valid f,?_,?_⟩
    · simp only [Derivation.forest,eq']
      exact congrArg (fun xs => Node.production nt part (bindArgs (cfg a named count) env args) xs :: next.forest) eq
    · let q : Request := ⟨nt,bindArgs (cfg a named count) env args,part ++ ts,r⟩
      have eqP : (orderedChoice (cfg b named count) nt → P q) ↔
          (orderedChoice (cfg a named count) nt → P q) := by rw [priority b a]
      exact and_congr eqP (and_congr ok ok')
  | token => contradiction

theorem contender_one (b : Bool) (P : Request → Prop) (safe : r.rhs.all localAtom)
    (ok : contender (cfg a named count) P env src r) : contender (cfg b named count) P env src r := by
  obtain ⟨enabled,part,rest,split,h,d,nested⟩ := ok
  obtain ⟨e,_,eq⟩ := transport b P d safe
  rw [check a b] at h
  exact ⟨enabled,part,rest,split,h,e,eq.mpr nested⟩

theorem first_one (b : Bool) (P : Request → Prop) (q : Request)
    (ok : first (cfg a named count) P q) : first (cfg b named count) P q := by
  intro active
  have same : orderedChoice (cfg a named count) q.nt := by rw [priority a b]; exact active
  have h : q.nt = .RegExpUnicodeEscapeSequence := by simpa [orderedChoice,cfg,config] using active
  have normal : regular q.nt := by rw [h]; rfl
  obtain ⟨pre,post,eq,no⟩ := ok same
  refine ⟨pre,post,(table normal).trans eq,?_⟩
  intro prior mem yes
  have inside : prior ∈ productions (cfg a named count) q.nt :=
    eq.symm ▸ List.mem_append_left _ mem
  exact no prior mem (contender_one _ _ (closed normal inside) yes)

/-- Earlier alternatives are matched recursively. Uniqueness of that
fixed point transfers priority without discarding nested competitors. -/
theorem eligible_eq (a b named : Bool) (count : Nat) :
    eligible (cfg a named count) = eligible (cfg b named count) := by
  funext q
  apply propext
  apply Priority.unique
  intro req
  exact (eligible_iff _ _).trans ⟨first_one b _ _,first_one a _ _⟩

end Ecma262.RegExp.PatternSyntaxAudit.Unicode
