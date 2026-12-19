import Checks.TailBranchDeclaration
import Ecma262.Grammar.FunctionEarlyAudit
import Ecma262.Grammar.TriviaAudit.Spacing
import Ecma262.Grammar.TokenAudit.FastPunctuation
import Ecma262.Runtime.DynamicEarlyAuditNumeric

namespace Checks.TailBranch.Lex
open Ecma262 Grammar TokenAudit
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

/-- A number cannot consume a right parenthesis. Check all the generated
numeric productions, including the recursive digit lists. -/
def numeric (n : NT) := decide (NT.NumericLiteralSeparator.ctorIdx ≤ n.ctorIdx ∧
    n.ctorIdx ≤ NT.HexDigit.ctorIdx)

def safe : Atom → Bool
  | .call nt _ => numeric nt
  | .chars text => !text.contains 41
  | .opt a => safe a
  | _ => false

theorem rules {n : NT} {r : Rule} (yes : numeric n = true) (mem : r ∈ productions {} n) :
    r.rhs.all safe = true := by
  suffices (productions {} n).all (fun row => row.rhs.all safe) = true from
    List.all_eq_true.mp this r mem
  cases n <;> first | contradiction | rfl

theorem no_paren {atoms : List Atom} {ts rest part : Grammar.Stream} {ρ : Env}
    (d : Derivation {} (productions {}) ρ atoms ts rest)
    (ok : atoms.all safe = true) (eq : ts = part ++ rest) : 41 ∉ spelling part := by
  induction d generalizing part with
  | done =>
    rw [List.append_cancel_right (eq.symm.trans (List.nil_append _).symm)]
    simp [spelling]
  | chars text next ih =>
    obtain ⟨tail,rfl⟩ := next.suffix
    rw [← List.append_assoc] at eq
    rw [← List.append_cancel_right eq,show ∀ l r : Grammar.Stream,
      spelling (l ++ r) = spelling l ++ spelling r from fun _ _ => List.flatMap_append,
      Notation.spelling_input,text]
    obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp ok
    exact fun hit => (List.mem_append.mp hit).elim (by simpa [safe] using first) (ih later rfl)
  | char | noLT | word | token | look => have := (Bool.and_eq_true_iff.mp ok).1; contradiction
  | take _ ih => exact ih ok eq
  | skip _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2 eq
  | call member _ sub check next inner later =>
    obtain ⟨tail,rfl⟩ := next.suffix
    rw [← List.append_assoc] at eq
    rw [← List.append_cancel_right eq,show ∀ l r : Grammar.Stream,
      spelling (l ++ r) = spelling l ++ spelling r from fun _ _ => List.flatMap_append]
    obtain ⟨first,remaining⟩ := Bool.and_eq_true_iff.mp ok
    exact fun hit => (List.mem_append.mp hit).elim (inner (rules first member) rfl)
      (later remaining rfl)

def others : List NT := TriviaAudit.nonHash.filter (fun n => !numeric n) ++
  [.HashbangComment,.PrivateIdentifier]

theorem excluded : ParseFailure.Closed {} others 49 := by decide +kernel

theorem keep {tail rest : Source} : ¬trivia {} (49::tail) rest := by
  rintro (h|h|h|h|h) <;> exact ParseFailure.Closed.noLexical excluded (by decide) h

theorem only {g : Goal} {tail rest : Source} :
    lexical {} g.nt (49::tail) rest ↔ lexical {} .NumericLiteral (49::tail) rest := by
  rw [token_iff keep]
  constructor
  · rintro ⟨n,m,h⟩
    rcases List.mem_append.mp m with a|b
    · simp only [common,List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact h | exact (ParseFailure.Closed.noLexical excluded (by decide) h).elim
    · have all : ∀ goal : Goal, (extra goal).all others.contains = true := by
        intro goal; cases goal <;> rfl
      exact (ParseFailure.Closed.noLexical excluded
        (List.contains_iff_mem.mp (List.all_eq_true.mp (all _) n b)) h).elim
  · intro h
    exact ⟨.NumericLiteral,List.mem_append.mpr (.inl (by decide)),h⟩

theorem number (g : Goal) (tail : Source) :
    Longest {} g (49::110::41::tail) [49,110] (41::tail) := by
  refine ⟨rfl,by simp,(only (g := g)).mpr ?_,?_,?_⟩
  · apply (Runtime.DynamicEarlyAudit.Numeric.numericLiteral (c := {}) (xs := [49,110])
      (rest := []) (tail := 41::tail)).mpr
    refine ⟨Derivation.call (part := input [49,110]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done⟩
    refine Derivation.call (part := input [49,110]) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [49]) (ts := input [110]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [49]) (ts := input [110]) rfl .done) rfl (.skip ?_)
    firstRule (input [110])
    exact .chars (ps := [110]) (ts := []) rfl .done
  · intro rest other
    obtain ⟨chunk,eq⟩ := TriviaAudit.suffix (body := [.call g.nt []]) other
    obtain ⟨d⟩ := (only (g := g)).mp other
    have absent := no_paren (part := input chunk) d rfl
      (by rw [eq];exact List.map_append)
    rw [Notation.spelling_input] at absent
    have size := congrArg List.length eq
    simp only [List.length_cons,List.length_append] at size
    rcases chunk with _|⟨a,_|⟨b,_|⟨p,ps⟩⟩⟩
    all_goals try simp only [List.length_cons,List.length_nil] at size; simp; omega
    have third : p = 41 := (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).1.symm
    exact (absent (List.mem_map.mpr ⟨p,by simp,by rw [third];rfl⟩)).elim
  · intro _ endPos
    have closed : ParseFailure.Closed {}
        [.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart,.DecimalDigit] 41 := rfl
    exact ⟨ParseFailure.Closed.noLexical closed (by decide),
      ParseFailure.Closed.noLexical closed (by decide)⟩


open ASI FunctionEarlyAudit.Scanner FormatControls

def Here (t : Token) (tail : Source) :=
  ∀ g : Goal, Longest {} g (t.text ++ tail) t.text tail ∧ ¬trivia {} (t.text ++ tail) tail

def ScanFrom (goal : NT) (a : List Argument) (before : Grammar.Stream)
    (pending src : Source) (ts : Grammar.Stream) : Prop :=
  ∃ gs, Lexed {} goal a before false pending gs src ts (List.replicate ts.length false)

variable {goal : NT} {a : List Argument} {before ts : Grammar.Stream} {src : Source} {t : Token}

theorem emit (ok : Here t (rawTokens ts)) (line : t.lineBefore = containsLT t.leading)
    (next : ScanFrom goal a (before ++ [t]) [] (rawTokens ts) ts) :
    ScanFrom goal a before t.leading (t.text ++ rawTokens ts) (t::ts) := by
  obtain ⟨gs,later⟩ := next
  obtain ⟨r,tail,ctx⟩ := Chart.StableGoal.context {} goal a before false
  obtain ⟨step,keep⟩ := ok (chooseGoal false r tail)
  obtain ⟨text,nl,lead⟩ := t
  change nl = containsLT lead at line
  subst nl
  exact ⟨_,.emit (inserted := false) ctx (by intro eq; cases eq) step keep later⟩

theorem ordinary (test : ∀ g, FunctionEarlyAudit.Scanner.one g t (rawTokens ts) = true) (line : t.lineBefore = false)
    (clean : t.leading = [])
    (next : ScanFrom goal a (before ++ [t]) [] (rawTokens ts) ts) :
    ScanFrom goal a before [] (rawTokens (t::ts)) (t::ts) := by
  have e := emit (t := t) (fun g => item (test g)) (by rw [line,clean];rfl) next
  rw [clean] at e
  change ScanFrom _ _ _ _ (t.leading ++ t.text ++ rawTokens ts) _
  rw [clean,List.nil_append]
  exact e

theorem separator (next : ScanFrom goal a before [32] src ts) :
    ScanFrom goal a before [] (32::src) ts := by
  obtain ⟨gs,later⟩ := next
  obtain ⟨r,tail,ctx⟩ := Chart.StableGoal.context {} goal a before false
  have white : White 32 := (white_iff 32).mpr (by decide)
  exact ⟨_,.discard ctx (white_longest {} _ white src (fun _ => rfl))
    (.inl ((white_lexical {} 32 src src).mpr ⟨white,rfl⟩)) later⟩

theorem question_next : Here question (rawTokens (callTokens ++ [colon,x,semi])) := by
  intro g
  have guard := FastPunctuation.safe (p := 63) (g := g)
    (tail := rawTokens (callTokens ++ [colon,x,semi])) (by decide) (by cases g <;> rfl)
  exact ⟨FastPunctuation.longest guard (fun h => by cases h.2) (by decide),
    FastPunctuation.keep guard⟩

theorem scan (goal : NT) (a : List Argument) (pre : Grammar.Stream) :
    ScanFrom goal a pre [] (rawTokens declaration) declaration := by
  refine ordinary (t := keyword) (by intro g; cases g <;> rfl) rfl rfl ?_
  refine separator (src := nameF.text ++ rawTokens (eqTok::source ++ [semi])) ?_
  refine emit (t := nameF) (fun g => item (t := nameF) (by cases g <;> rfl)) rfl ?_
  iterate 4 refine ordinary (by intro g; cases g <;> rfl) rfl rfl ?_
  refine emit (t := question) question_next rfl ?_
  iterate 4 refine ordinary (by intro g; cases g <;> rfl) rfl rfl ?_
  refine emit (t := big) (ts := [rp,colon,x,semi]) (fun g => ⟨number g [58,120,59],keep⟩) rfl ?_
  iterate 4 refine ordinary (by intro g; cases g <;> rfl) rfl rfl ?_
  exact ⟨[],.eof (.inl rfl)⟩

def raw : Source := [99,111,110,115,116,32,70,61,120,61,62,120,63,70,40,120,45,49,110,41,58,120,59]

theorem front :
    RefinedText {} .LexicalDeclaration [.on .In] raw tree.val ∧
    SourceCode.checkTree {strict := true} {} tree.val = .ok () ∧
    ValidExpressions {strict := true} false false tree.val := by
  refine ⟨?_,rfl,FunctionEarlyAudit.expressions rfl rfl⟩
  obtain ⟨gs,lex⟩ := scan .LexicalDeclaration [.on .In] []
  exact RefinedText.parsed lex decl (by
    iterate 16 refine .copy (fun h => Bool.false_ne_true h.1) ?_
    exact .finish) ⟨tree.property,rfl⟩

end Checks.TailBranch.Lex
