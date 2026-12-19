module

public import Ecma262.RegExp.Static.Order

@[expose] public section

namespace Ecma262.RegExp.PatternGrammar
open Grammar
namespace Priority

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A nested competitor may be arbitrarily deep. Decrease first by the
remaining input length, then by dependencies among ordered productions
that can begin at exactly the same position. Unordered calls do not
themselves require priority decisions. -/
def level : NT → Nat
  | .Term => 7
  | .Assertion | .ExtendedAtom => 2
  | .AtomEscape | .ClassEscape => 4
  | .CharacterEscape => 3
  | .IdentityEscape => 2
  | .QuantifiableAssertion | .InvalidBracedQuantifier | .ExtendedPatternCharacter
  | .SourceCharacterIdentityEscape | .ClassAtomNoDash | .ClassControlLetter
  | .RegExpUnicodeEscapeSequence => 1
  | .Atom | .PatternCharacter | .SourceCharacter | .Quantifier | .QuantifierPrefix
  | .CharacterClass | .DecimalEscape | .NonZeroDigit | .DecimalDigits | .DecimalDigit
  | .NumericLiteralSeparator | .CharacterClassEscape | .ControlEscape | .HexEscapeSequence
  | .LegacyOctalEscapeSequence | .OctalDigit | .NonZeroOctalDigit | .ZeroToThree
  | .FourToSeven | .SyntaxCharacter => 0
  | _ => 8

def lexical (nt : NT) : Bool :=
  decide (nt.ctorIdx < NT.IdentifierReference.ctorIdx ∨ NT.Pattern.ctorIdx ≤ nt.ctorIdx)

def allowed : Atom → Bool
  | .token .. => false
  | .call nt _ => lexical nt
  | .opt a => allowed a
  | _ => true

def cost : Atom → Nat
  | .call nt _ => level nt
  | .opt a => cost a
  | _ => 0

def consumes : Atom → Bool
  | .chars (_::_) => true
  | _ => false

def depth : List Atom → Nat
  | [] => 0
  | a :: as => if consumes a then 0 else max (cost a) (depth as)

theorem depth_bound (as : List Atom) : depth as ≤ 8 := by
  have limit (a : Atom) : cost a ≤ 8 := by
    induction a with
    | call nt _ => change level nt ≤ 8; cases nt <;> decide
    | opt _ ih => exact ih
    | _ => exact Nat.zero_le _
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [depth]
    split
    · exact Nat.zero_le _
    · exact Nat.max_le.mpr ⟨limit a,ih⟩

def check (c : Config) (nt : NT) :=
  !lexical nt || (productions c nt).all fun r =>
    r.rhs.all allowed && decide (depth r.rhs + (orderedChoice c nt).toNat ≤ level nt)

theorem check_all (c : Config) :
    (List.range (NT.ClassControlLetter.ctorIdx + 1)).all (fun i => check c (NT.ofNat i)) := by
  cases c
  rename_i annex modGoal _ unicode _ _
  cases annex <;> cases modGoal <;> cases unicode <;> rfl

theorem certificate (c : Config) (nt : NT) : check c nt := by
  have index : nt.ctorIdx ≤ NT.ClassControlLetter.ctorIdx := by cases nt <;> decide
  have good := List.all_eq_true.mp (check_all c) nt.ctorIdx
    (List.mem_range.mpr (Nat.lt_succ_of_le index))
  rwa [show NT.ofNat nt.ctorIdx = nt by cases nt <;> rfl] at good

theorem rule_bound (lex : lexical nt) (mem : r ∈ productions c nt) :
    r.rhs.all allowed ∧ depth r.rhs + (orderedChoice c nt).toNat ≤ level nt := by
  have cert := certificate c nt
  simp only [check,lex,Bool.not_true,Bool.false_or] at cert
  simpa using List.all_eq_true.mp cert _ mem

structure Request where
  nt : NT
  env : Env
  source : Grammar.Stream
  rule : Rule

def Request.rank (q : Request) : Nat := 9 * q.source.length + level q.nt

def obeys (P : Request → Prop) (d : Derivation c (productions c) env body src rest) : Prop :=
  match d with
  | .done => True
  | .chars _ next | .word _ next | .char _ next | .noLT _ next | .look _ next
  | .skip next | .take next => obeys P next
  | .call (r := r) (nt := nt) (ρ := e) (args := a) (part := part) (ts := suffix)
      _ _ sub _ next =>
    (orderedChoice c nt → P ⟨nt,bindArgs c e a,part ++ suffix,r⟩) ∧
      obeys P sub ∧ obeys P next
  | .token sub next => obeys P sub ∧ obeys P next


theorem allowed_cons : (a::as).all allowed ↔ allowed a ∧ as.all allowed := by simp

theorem move {P Q : Request → Prop} (d : Derivation c (productions c) env body src rest)
    (safe : body.all allowed)
    (prior : ∀ q, q.rank ≤ 9 * src.length + depth body → (P q ↔ Q q)) :
    obeys P d ↔ obeys Q d := by
  induction d with
  | done => rfl
  | @chars text _ body ts _ ps eq next ih =>
    apply ih (allowed_cons.mp safe).2
    intro q bound
    apply prior
    subst text
    simp only [input,List.length_append,List.length_map]
    cases ps with
    | nil => simpa [depth,cost,consumes] using bound
    | cons p ps =>
      have h := depth_bound body
      simp only [List.length_cons]
      omega
  | word _ _ ih | char _ _ ih | noLT _ _ ih | look _ _ ih | skip _ ih =>
    apply ih (allowed_cons.mp safe).2
    intro q bound
    apply prior
    simp only [List.length_cons,depth,consumes,Bool.false_eq_true,↓reduceIte]
    omega
  | @take _ a body _ _ _ ih =>
    obtain ⟨head,tail⟩ := allowed_cons.mp safe
    apply ih (allowed_cons.mpr ⟨head,tail⟩)
    intro q bound
    apply prior
    rw [depth] at bound
    rw [depth]
    simp only [consumes,cost,Bool.false_eq_true,↓reduceIte]
    split at bound <;> omega
  | @call nt r env args part ts body rest mem _ _ _ _ sub tail =>
    obtain ⟨head,more⟩ := allowed_cons.mp safe
    obtain ⟨ok,smaller⟩ := rule_bound (nt := nt) head mem
    simp only [depth,cost,consumes,Bool.false_eq_true,↓reduceIte] at prior
    rw [obeys,obeys]
    refine and_congr (imp_congr_right fun _ => prior _ ?_) (and_congr (sub ok ?_) (tail more ?_))
    · simp only [Request.rank]
      omega
    · intro q bound
      apply prior
      omega
    · intro q bound
      apply prior
      simp only [List.length_append]
      omega
  | token => contradiction

def contender (c : Config) (P : Request → Prop) (e : Env) (src : Grammar.Stream)
    (rule : Rule) : Prop :=
  (∀ p b, (p,b) ∈ rule.conditions → e p = b) ∧
  ∃ part rest, src = part ++ rest ∧ rule.check.holds c (spelling part) = true ∧
    ∃ d : Derivation c (productions c) e rule.rhs src rest, obeys P d

def first (c : Config) (P : Request → Prop) (q : Request) : Prop :=
  orderedChoice c q.nt →
    ∃ before after, productions c q.nt = before ++ q.rule :: after ∧
      ∀ prior ∈ before, ¬contender c P q.env q.source prior

theorem prior_lexical (ordered : orderedChoice c nt) : lexical nt := by
  simp only [orderedChoice,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
    List.mem_cons,List.not_mem_nil,or_false] at ordered
  rcases ordered with rfl|⟨_,h⟩
  · rfl
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- A competing derivation can mention only smaller priority requests.
Recursion through Alternative (left recursive) and Disjunction (right
recursive) introduces no request for either symbol, since Annex B gives
priority to neither of those productions. -/
theorem lower {P Q : Request → Prop} (q : Request)
    (agree : ∀ child, child.rank < q.rank → (P child ↔ Q child)) :
    first c P q ↔ first c Q q := by
  unfold first
  apply imp_congr_right
  intro priority
  apply exists_congr
  intro before
  apply exists_congr
  intro after
  apply and_congr_right
  intro split
  apply forall_congr'
  intro r
  apply forall_congr'
  intro mem
  have rule : r ∈ productions c q.nt := by rw [split]; exact List.mem_append_left _ mem
  obtain ⟨safe,step⟩ := rule_bound (prior_lexical priority) rule
  rw [priority] at step
  change depth r.rhs + 1 ≤ level q.nt at step
  unfold contender
  apply not_congr
  refine and_congr_right fun _ => exists_congr fun part => exists_congr fun rest => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun d => ?_
  apply move d safe
  intro child h
  apply agree
  unfold Request.rank at *
  omega

def eligible (c : Config) : Request → Prop :=
  (measure Request.rank).wf.fix (C := fun _ => Prop) fun q recur =>
    first c (fun child => ∃ h : child.rank < q.rank, recur child h) q

theorem eligible_iff (c : Config) (q : Request) :
    eligible c q ↔ first c (eligible c) q := by
  unfold eligible
  rw [WellFounded.fix_eq]
  apply lower
  intro child h
  exact ⟨fun ⟨_,ok⟩ => ok,fun ok => ⟨h,ok⟩⟩

/-- The recursive priority policy is uniquely determined by checking
the grammar's earlier alternatives under that same policy. -/
theorem unique {P : Request → Prop} (solution : ∀ q, P q ↔ first c P q) (q : Request) :
    P q ↔ eligible c q := by
  induction q using (measure Request.rank).wf.induction with
  | h q ih =>
    rw [solution q,eligible_iff]
    exact lower q ih

end Priority

/-- Unlike the conservative certificate `ordered`, this tests each
earlier candidate under the grammar's own nested priority rules. -/
def recursivelyOrdered (d : Derivation c (productions c) env body src rest) : Prop :=
  Priority.obeys (Priority.eligible c) d

theorem ordered_recursively (d : Derivation c (productions c) env body src rest)
    (h : ordered d) : recursivelyOrdered d := by
  induction d with
  | done => trivial
  | chars _ _ ih | char _ _ ih | word _ _ ih | noLT _ _ ih | look _ _ ih
  | skip _ ih | take _ ih => exact ih h
  | call _ _ _ _ _ sub next =>
    rcases h with ⟨first,head,tail⟩
    refine ⟨fun flag => (Priority.eligible_iff _ _).mpr ?_,sub head,next tail⟩
    obtain ⟨before,after,eq,prior⟩ := first flag
    refine fun _ => ⟨before,after,eq,?_⟩
    rintro r mem ⟨enabled,part,suffix,split,check,d,_⟩
    exact prior r mem ⟨enabled,part,suffix,split,check,⟨d⟩⟩
  | token _ _ sub next => exact ⟨sub h.1,next h.2⟩

end Ecma262.RegExp.PatternGrammar
