module

public import Ecma262.Grammar.TriviaAudit.Multi

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

open ASI

variable {goal : NT} {args : List Argument} {before ts : Stream} {first r t : Bool}
    {pending : Source} {gs : List (Bool × Bool)} {marks : List Bool} {token : Token}

/-- Even when ASI probes a different lexical context, the same pair
of goal bits at this position has the same maximal input element.
Discarding it retains its spelling and consumes the initial goal. -/
theorem discard (step : Longest c (chooseGoal first r t) src chunk rest)
    (skip : trivia c src rest) :
    Lexed c goal args before first pending ((r,t)::gs) src ts marks ↔
      lexicalContext c goal args before first r t ∧
      Lexed c goal args before false (pending ++ chunk) gs rest ts marks := by
  constructor
  · intro d
    cases d with
    | discard ctx hit _ next =>
      obtain ⟨rfl,rfl⟩ := step.unique hit
      exact ⟨ctx,next⟩
    | emit _ _ hit no _ =>
      obtain ⟨rfl,rfl⟩ := step.unique hit
      exact False.elim (no skip)
  · exact fun ⟨ctx,next⟩ => .discard ctx step skip next

theorem hashbang_asi (clean : containsLT chunk = false) (stop : EndLine rest) :
    Lexed c goal args before true pending ((r,t)::gs) (35::33::(chunk ++ rest)) ts marks ↔
      lexicalContext c goal args before true r t ∧
      Lexed c goal args before false (pending ++ (35::33::chunk)) gs rest ts marks :=
  discard (hash_longest clean stop) (.inr (.inr (.inr (.inl (hashbang.mpr ⟨_,rfl,clean⟩)))))

theorem no_late_hashbang : ¬ Lexed c goal args before false pending gs (35::33::src) ts marks := by
  intro d
  cases d.scan with
  | @discard _ r t _ _ _ _ _ _ step _ _
  | @emit _ r t _ _ _ _ _ _ step _ _ =>
    have goal := (hash_goal.mp step.recognized).1
    cases r <;> cases t <;> contradiction

theorem single_asi (clean : containsLT chunk = false) (stop : EndLine rest) :
    Lexed c goal args before first pending ((r,t)::gs) (47::47::(chunk ++ rest)) ts marks ↔
      lexicalContext c goal args before first r t ∧
      Lexed c goal args before false (pending ++ (47::47::chunk)) gs rest ts marks :=
  discard (single_longest clean stop) (.inr (.inr (.inl (comment (single.mpr ⟨_,rfl,clean⟩)))))

theorem multi_asi (ordinary : ¬Web c) (text : Open chunk) :
    Lexed c goal args before first pending ((r,t)::gs) (47::42::(chunk ++ 42::47::rest)) ts marks ↔
      lexicalContext c goal args before first r t ∧
      Lexed c goal args before false (pending ++ (47::42::(chunk ++ [42,47]))) gs rest ts marks := by
  have grammar : productions c .Comment = rulesComment := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_right ordinary
  unfold rulesComment at grammar
  exact discard (multi_longest ordinary text)
    (.inr (.inr (.inl ((alternatives grammar).mpr (.inl ((multi ordinary).mpr ⟨_,rfl,text⟩))))))

/-- Every emitted token records the complete intervening trivia.
The line flag is existential, so several breaks or a CRLF inside a
comment have precisely the same syntactic force as one break. -/
theorem next (scan : Scan c first pending gs src (token::ts)) :
    ∃ extra, token.leading = pending ++ extra ∧
      token.lineBefore = (containsLT pending || containsLT extra) := by
  generalize eq : token::ts = xs at scan
  induction scan with
  | endOfInput => contradiction
  | @discard _ _ _ _ chunk _ pending _ _ _ _ _ ih =>
    obtain ⟨more,lead,flag⟩ := ih eq
    exact ⟨chunk ++ more,by rw [lead,List.append_assoc],by rw [flag,append,append,Bool.or_assoc]⟩
  | emit =>
    cases eq
    exact ⟨[],by simp,by simp [containsLT]⟩

theorem line_before (scan : Scan c first pending gs src (token::ts))
    (has : containsLT pending = true) : token.lineBefore = true := by
  obtain ⟨_,_,h⟩ := next scan
  rw [h,has];rfl

theorem line_boundary (h : Line p) (scan : Scan c first pending gs (p::src) (token::ts)) :
    token.lineBefore = true := by
  cases scan with
  | discard step _ more =>
    apply line_before more
    rw [append]
    have atStart : ∀ {ls rs : Source}, p::src = ls ++ rs → ls ≠ [] → p ∈ ls := by
      rintro (_|⟨q,qs⟩) rs eq nonempty
      · contradiction
      · exact List.mem_cons.mpr (.inl (List.cons.inj eq).1)
    rw [contains.mpr ⟨_,atStart step.parts step.nonempty,h⟩,Bool.or_true]
  | emit step keep _ => exact False.elim (keep (line_trivia h step.recognized))

private theorem end_break (atEnd : EndLine rest) (scan : Scan c first pending gs rest (token::ts)) :
    token.lineBefore = true := by
  cases rest with
  | cons => exact line_boundary atEnd scan
  | nil =>
    cases scan with
    | discard s _ _ | emit s _ _ =>
      exact False.elim (s.nonempty (List.append_eq_nil_iff.mp s.parts.symm).1)

theorem hashbang_break (scan : Scan c true pending gs (35::33::src) (token::ts)) :
    token.lineBefore = true := by
  cases scan with
  | discard step _ more =>
    exact end_break (hashbang_end step ((hash_goal.mp step.recognized).2)) more
  | emit step keep _ =>
    exact False.elim (keep (.inr (.inr (.inr (.inl (hash_goal.mp step.recognized).2)))))

/-- A single-line comment contributes no terminator. If a real token
does follow it, the separately scanned terminator sets its line bit. -/
theorem single_break (scan : Scan c first pending gs (47::47::src) (token::ts)) :
    token.lineBefore = true := by
  cases scan with
  | discard step _ more => exact end_break (single_forced step).2 more
  | emit step keep _ =>
    exact False.elim (keep (.inr (.inr (.inl (comment (single_forced step).1)))))

theorem multi_break (d : Lexed c goal args before first pending ((r,t)::gs)
    (47::42::(chunk ++ 42::47::rest)) (token::ts) marks)
    (ordinary : ¬Web c) (text : Open chunk) (has : containsLT chunk = true) :
    token.lineBefore = true := by
  have more := ((multi_asi ordinary text).mp d).2
  apply line_before more.scan
  rw [append,cons,cons (p := 42),append,has]; simp

/-- Direct link to the restricted-production rule, including the
actual role of the inserted semicolon and the permitted-token premise. -/
theorem restricted_multi (d : Lexed c goal args before first pending ((r,t)::gs)
    (47::42::(chunk ++ 42::47::rest)) (token::ts) marks)
    (ordinary : ¬Web c) (text : Open chunk) (has : containsLT chunk = true)
    (site : restrictedToken c goal args before token ts)
    (nonempty : role ≠ SemicolonRole.emptyStatement) (separator : role ≠ .forSeparator) :
    BeforeToken c goal args before token ts role := by
  apply BeforeToken.restricted site
  rw [multi_break d ordinary text has]
  cases role <;> first | contradiction | rfl

end Ecma262.Grammar.TriviaAudit
