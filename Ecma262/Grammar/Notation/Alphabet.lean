module

public import Ecma262.Grammar.Notation.Lookahead

@[expose] public section

namespace Ecma262.Grammar.Notation

inductive Family where
  | syntactic | lexical | regexp | runtime
  deriving DecidableEq

/-- Generated nonterminals occur in first-definition order. The
Annex B additions follow the main grammar blocks. -/
def family (nt : NT) : Family :=
  let i := nt.ctorIdx
  if i < NT.SourceCharacter.ctorIdx then .runtime
  else if i < NT.IdentifierReference.ctorIdx then .lexical
  else if i < NT.UTCOffset.ctorIdx then .syntactic
  else if i < NT.Pattern.ctorIdx then .runtime
  else if i < NT.FirstCommentLine.ctorIdx then .regexp
  else if i < NT.QuantifiableAssertion.ctorIdx then .lexical
  else .regexp

def Family.colons : Family → Nat
  | .syntactic => 1
  | .lexical | .regexp => 2
  | .runtime => 3

def basicLatin (text : List Nat) : Bool := text.all (· < 128)

def wellFormedLook (syntaxMode : Bool) : Look → Bool
  | .noLT => syntaxMode
  | .word ws =>
    !ws.isEmpty && ws.all fun text =>
      !text.isEmpty && basicLatin text && (syntaxMode || text.length == 1)

def compatible (syntaxMode : Bool) : Atom → Bool
  | .chars text => !syntaxMode && !text.isEmpty &&
      (basicLatin text || [[8232],[8233],[65279]].contains text)
  | .char _ => !syntaxMode
  | .word text => syntaxMode && !text.isEmpty && basicLatin text
  | .token nt _ => syntaxMode && family nt == .lexical
  | .call nt _ => syntaxMode == (family nt == .syntactic)
  | .noLT => syntaxMode
  | .look _ alts => !alts.isEmpty && alts.all fun seq =>
      width seq > 0 && seq.all (wellFormedLook syntaxMode)
  | .opt a => compatible syntaxMode a

def variants (nt : NT) := productions {} nt ++ productions { annexB := true } nt

set_option maxHeartbeats 2000000 in
theorem variant (member : r ∈ productions c nt) : r ∈ variants nt := by
  apply List.mem_append.mpr
  suffices productions c nt = productions {} nt ∨
      productions c nt = productions {annexB := true} nt by
    rcases this with h|h
    · exact .inl (h ▸ member)
    · exact .inr (h ▸ member)
  cases nt <;> first | exact .inl rfl | skip
  all_goals
    cases c with
    | mk annex moduleGoal strict unicode _ _ =>
      cases annex <;> cases moduleGoal <;> cases strict <;> cases unicode <;>
        first | exact .inl rfl | exact .inr rfl

def alphabetCertificate : Bool :=
  (List.range (NT.ClassControlLetter.ctorIdx+1)).all fun i =>
    let nt := NT.ofNat i
    (variants nt).all fun r => r.rhs.all (compatible (family nt == .syntactic))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem checked_alphabets : alphabetCertificate = true := by decide +kernel

theorem alphabet_rule (member : r ∈ productions c nt) :
    r.rhs.all (compatible (family nt == .syntactic)) = true := by
  have len : nt.ctorIdx < NT.ClassControlLetter.ctorIdx + 1 := by cases nt <;> decide
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  have rows := List.all_eq_true.mp checked_alphabets _ (List.mem_range.mpr len)
  rw [eq] at rows
  exact List.all_eq_true.mp rows _ (variant member)

theorem generated_look (member : r ∈ productions c nt)
    (look : Atom.look b alts ∈ r.rhs) :
    alts ≠ [] ∧ ∀ seq ∈ alts, 0 < width seq ∧ seq.all (wellFormedLook (family nt == .syntactic)) = true := by
  have h := List.all_eq_true.mp (alphabet_rule member) _ look
  have notEmpty : alts.isEmpty = false ↔ alts ≠ [] := by cases alts <;> simp
  simpa only [compatible,Bool.and_eq_true,Bool.not_eq_true',notEmpty,
    List.all_eq_true,decide_eq_true_eq,gt_iff_lt] using h


theorem generated_short (member : r ∈ productions c nt)
    (look : Atom.look b alts ∈ r.rhs) (body : List Atom) :
    Derives c ρ (.look b alts :: body) [] rest ↔
      b = false ∧ Derives c ρ body [] rest :=
  short_lookahead (ts := []) (fun seq mem => ((generated_look member look).2 seq mem).1) b body

/-- A derivation in a code-point grammar can only consume actual code
points, even if the initial stream has arbitrary token structure. -/
theorem points_only (d : Derivation c (productions c) ρ body ts rest)
    (h : body.all (compatible false) = true) : ∃ ps, ts = input ps ++ rest := by
  induction d with
  | done => exact ⟨[],rfl⟩
  | @chars _ _ _ _ _ ps _ _ ih =>
    obtain ⟨xs,rfl⟩ := ih (Bool.and_eq_true_iff.mp h).2
    exact ⟨ps ++ xs,by simp [input]⟩
  | word | token | noLT => simp [compatible] at h
  | @char _ _ _ _ _ p _ _ ih =>
    obtain ⟨xs,rfl⟩ := ih (Bool.and_eq_true_iff.mp h).2
    exact ⟨p :: xs,rfl⟩
  | look _ _ ih | skip _ ih => exact ih (Bool.and_eq_true_iff.mp h).2
  | take _ ih => exact ih h
  | call mem _ _ _ _ first second =>
    obtain ⟨symbol,restOK⟩ := Bool.and_eq_true_iff.mp h
    have ok := alphabet_rule mem
    simp only [compatible,beq_iff_eq] at symbol
    rw [←symbol] at ok
    obtain ⟨ps,eq⟩ := first ok
    have orig := List.append_cancel_right eq
    obtain ⟨xs,rfl⟩ := second restOK
    exact ⟨ps ++ xs,by simp [orig,input]⟩

theorem code_point_parse (d : Parse c nt args tokens)
    (code : family nt ≠ .syntactic) : ∃ ps, tokens = input ps := by
  have h : [.call nt args].all (compatible false) = true := by simp [compatible,code]
  simpa using points_only d h

/-- The lexical goal is one of the five two-colon input elements.
Regular expression syntax starts with Pattern, also a two-colon grammar. -/
theorem lexical_and_regexp (g : Goal) (d : Parse c g.nt [] xs) (p : Parse c .Pattern flags ys) :
    family g.nt = .lexical ∧ family .Pattern = .regexp ∧
    (∃ ps, xs = input ps) ∧ (∃ ps, ys = input ps) := by
  have lex : family g.nt = .lexical := by cases g <;> rfl
  exact ⟨lex,rfl,code_point_parse d (by rw [lex];decide),code_point_parse p (by decide)⟩

def runtimeGoals : List NT := [.StringNumericLiteral,.StrDecimalLiteral,.StringIntegerLiteral,.UTCOffset]

theorem runtime_grammar (goal : nt ∈ runtimeGoals) (d : Parse c nt args tokens) :
    (family nt).colons = 3 ∧ ∃ ps, tokens = input ps := by
  have h : family nt = .runtime := by
    simp only [runtimeGoals,List.mem_cons,List.not_mem_nil,or_false] at goal
    rcases goal with rfl|rfl|rfl|rfl <;> rfl
  exact ⟨by rw [h];rfl,code_point_parse d (by rw [h];decide)⟩

end Ecma262.Grammar.Notation
