module

public import Ecma262.Grammar.Chart.Source
public import Ecma262.Grammar.LexicalDeterminism.Literal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Slash
open ASI LexicalAudit LexicalDeterminism StableGoal

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {goal : NT} {args : List Argument} {ts before after : Stream}
    {first : Bool} {pending src chunk rest : Source} {t : Token}

/-- A cheap hint to avoid a second scan on files with only a copyright
header or line comments. Count slashes in pairs of prospective literals,
ignoring adjacent comment delimiters. No lexical decision relies on it. -/
private def countSlashes : Nat → Source → Bool
  | 0, _ => true
  | _+1, [] => false
  | n+1, [p] => n == 0 && p == 47
  | n+1, p :: q :: tail =>
    if (p == 47 && (q == 47 || q == 42)) || (p == 42 && q == 47) then
      countSlashes (n+1) tail
    else countSlashes (if p == 47 then n else n+1) (q :: tail)

def repeated (src : Source) : Bool := countSlashes 4 src

/-- This test merely singles out slash spellings longer than division or
division-assignment. It need not decide the regexp body or flag grammar. -/
def literal : Source → Bool
  | p :: _ :: tail => p == 47 && tail.contains 47
  | _ => false

private theorem last {xs : Source} (mem : 47 ∈ xs) :
    ∃ a b : Source, xs = a ++ 47 :: b ∧ 47 ∉ b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases more : 47 ∈ xs
    · obtain ⟨a,b,rfl,none⟩ := ih more
      exact ⟨x::a,b,rfl,none⟩
    · have := (List.mem_cons.mp mem).resolve_right more
      subst x
      exact ⟨[],xs,rfl,more⟩

private theorem spelling (yes : literal t.text = true) : ∃ b f, Spells t b f := by
  unfold literal at yes
  split at yes
  · rename_i x y ys eq
    obtain ⟨rfl,mark⟩ := Bool.and_eq_true_iff.mp yes |>.imp_left beq_iff_eq.mp
    obtain ⟨a,b,rfl,no⟩ := last (List.contains_iff_mem.mp mark)
    exact ⟨y :: a,b,eq,List.cons_ne_nil _ _,no⟩
  · contradiction

private theorem kind (d : Reaches c t after env parent body before role gap nt)
    (good : body.all literalAtom = true) (ok : Spells t b f) :
    nt = some .RegularExpressionLiteral := by
  induction d with
  | word word => exact (word_excluded (Bool.and_eq_true_iff.mp good).1 word ok).elim
  | token lex =>
    obtain ⟨p⟩ := lex
    exact congrArg some (token_kind (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1 p ok)
  | prior _ _ ih => exact ih (Bool.and_eq_true_iff.mp good).2
  | take _ ih =>
    apply ih
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨(Bool.and_eq_true_iff.mp good).1,rfl⟩
  | call mem _ _ _ ih =>
    exact ih (literal_rule (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1 mem)
  | restricted _ ih =>
    exact ih (by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).2).1)

/-- A complete syntactic parse certifies the regexp lexical goal at
every such token, independently of the unconsumed suffix. -/
theorem permitted (syn : syntactic goal = true)
    (d : Parse c goal args (before ++ t :: after)) (yes : literal t.text = true) :
    permits c goal args before .RegularExpressionLiteral := by
  obtain ⟨b,f,ok⟩ := spelling yes
  obtain ⟨role,gap,k,hit⟩ := Operands.allowedOfParse syn d
  have eq := kind hit (by simp [literalAtom,syntaxAtoms,syn]; rfl) ok
  subst k
  exact (permits_iff syn (.inl rfl) after).mpr ⟨t,role,gap,hit⟩

/-- Defer only the context proof for a non-trivia token. Lexical
maximality and progress are already known before recursive descent. -/
private structure Next (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) (src : Source) where
  chunk : Source
  rest : Source
  skip : Decidable (trivia c src rest)
  progress : rest.length < src.length
  sound : ∀ (pending : Source) (after : Stream),
    Parse c goal args (before ++ (@ite Stream _ skip after (⟨chunk,containsLT pending,pending⟩ :: after))) →
    ∃ r t, lexicalContext c goal args before first r t ∧
      Longest c (chooseGoal first r t) src chunk rest

private def next (syn : syntactic goal = true) (fuel : Nat)
    (before : Stream) (first : Bool) (src : Source) :
    Option (Next c goal args before first src) := do
  if slash : src.head? = some 47 then
    if !(TriviaAudit.fastTrivia c (chooseGoal first false false) src).isSome then
      let .ok (.found chunk rest step (.isFalse keep)) :=
        fastLongest (lookup c fuel) (chooseGoal first true false) src | none
      if yes : literal chunk then
        return ⟨chunk,rest,.isFalse keep,ContextSearch.progress step,by
          intro pending after d
          have re := permitted (c := c) (before := before)
            (t := ⟨chunk,containsLT pending,pending⟩) (after := after) syn d yes
          exact (partialGoal (c := c) (goal := goal) (args := args) (before := before)
            (first := first) (src := src) true false
            (fun _ => ⟨fun _ => re,fun _ => rfl⟩)
            (fun h => by rw [slash] at h; contradiction)).valid step⟩
      else none
  let .ok (some found) := StableGoal.select (lookup c fuel)
    (selectContext c goal args syn fuel) before first src | none
  return ⟨found.chunk,found.rest,found.skip,found.progress,fun _ _ _ => found.valid⟩

structure Scan (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) (pending src : Source) where
  tokens : Stream
  valid : Parse c goal args (before ++ tokens) →
    ∃ gs, Lexed c goal args before first pending gs src tokens (List.replicate tokens.length false)

/-- Make one pass with no insertions. Every non-comment slash is
tentatively a regexp. Reject the guess unless a complete parse later
justifies *each* of those lexical choices at its actual prefix. -/
def scan (c : Config) (goal : NT) (args : List Argument)
    (syn : syntactic goal = true) (fuel : Nat)
    (before : Stream) (first : Bool) (pending src : Source) :
    Option (Scan c goal args before first pending src) :=
  match src with
  | [] => some ⟨[],fun _ => ⟨[],.eof (.inl rfl)⟩⟩
  | hd :: tl => do
    let hit ← next (c := c) (args := args) syn fuel before first (hd :: tl)
    match tr : hit.skip with
    | .isTrue skip =>
      let tail ← scan c goal args syn fuel before false (pending ++ hit.chunk) hit.rest
      return ⟨tail.tokens,by
        intro d
        have ctx := hit.sound pending tail.tokens
        rw [tr] at ctx
        obtain ⟨_,_,actual,step⟩ := ctx d
        obtain ⟨_,later⟩ := tail.valid d
        exact ⟨_,.discard actual step skip later⟩⟩
    | .isFalse keep =>
      let tok : Token := ⟨hit.chunk,containsLT pending,pending⟩
      let tail ← scan c goal args syn fuel (before ++ [tok]) false [] hit.rest
      return ⟨tok :: tail.tokens,by
        intro d
        have ctx := hit.sound pending tail.tokens
        rw [tr] at ctx
        obtain ⟨_,_,actual,step⟩ := ctx d
        obtain ⟨_,later⟩ := tail.valid (by rw [List.append_assoc]; exact d)
        rw [List.length_cons,List.replicate_succ]
        exact ⟨_,.emit (inserted := false) actual (by intro h; contradiction) step keep later⟩⟩
termination_by src.length
decreasing_by all_goals exact hit.progress

theorem aligned (ts : Stream) : Augmented ts ts (List.replicate ts.length false) := by
  induction ts with
  | nil => exact .finish
  | cons t ts ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .emit false t ih

abbrev First (c : Config) (goal : NT) (args : List Argument) (src : Source) :=
  Scan c goal args [] (goal == .Script || goal == .Module) [] src

def certified (s : First c goal args src) (d : Parse c goal args s.tokens) :
    FastContextual c goal args src :=
  ⟨s.tokens,s.tokens,List.replicate s.tokens.length false,s.valid d,aligned _⟩

private theorem unmarked {xs ys : Stream}
    (a : Lexed c goal args before first pending gs src xs ms)
    (b : Lexed c goal args before first pending hs src ys ns)
    (left : ms.any id = false) (right : ns.any id = false) : ms = ns := by
  induction a generalizing hs ys ns with
  | eof opt =>
    cases b with
    | eof opt' => rcases opt with rfl|rfl <;> rcases opt' with rfl|rfl <;> first | rfl | contradiction
    | discard _ step _ _ | emit _ _ step _ _ =>
      exact (Nat.not_lt_zero _ (ContextSearch.progress step)).elim
  | discard ctx step skip _ ih =>
    cases b with
    | eof => exact (Nat.not_lt_zero _ (ContextSearch.progress step)).elim
    | discard other next _ tail =>
      rw [ctx.unique other] at step
      obtain ⟨rfl,rfl⟩ := step.unique next
      exact ih tail left right
    | emit _ _ next keep _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees step next skip
      exact (keep skip).elim
  | @emit ins _ _ _ _ _ _ _ _ _ _ _ ctx _ step keep _ ih =>
    cases b with
    | eof => exact (Nat.not_lt_zero _ (ContextSearch.progress step)).elim
    | discard _ next skip _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees next step skip
      exact (keep skip).elim
    | @emit ins' _ _ _ _ _ _ _ _ _ _ _ other _ next _ tail =>
      cases ins <;> cases ins' <;> try contradiction
      rw [ctx.unique other] at step
      obtain ⟨rfl,rfl⟩ := step.unique next
      exact congrArg (List.cons false) (ih tail left right)

theorem sameData (x y : FastContextual c goal args src) (eq : x.marks = y.marks) : x = y := by
  obtain ⟨xs,ts,ms,⟨gs,a⟩,p⟩ := x
  obtain ⟨ys,us,ns,⟨hs,b⟩,q⟩ := y
  change ms = ns at eq
  subst ns
  cases lexed_unique a b rfl
  cases p.unique q
  rfl

theorem sameFirst (x y : FastContextual c goal args src)
    (left : x.marks.any id = false) (right : y.marks.any id = false) : x = y := by
  obtain ⟨_,a⟩ := x.lexed
  obtain ⟨_,b⟩ := y.lexed
  exact sameData x y (unmarked a b left right)

/-- Recover the actual successful continuation even if tryChoices
skipped a failed or exhausted alternative. -/
theorem scanned {α ε : Type} {answer : α} (find : Lookup c ε)
    (oracle : Oracle c goal args ε) (reject : RejectOracle c goal args ε)
    (strategy : InsertionStrategy) (gate : Stream → Bool)
    (index : Nat) (before : Stream) (first : Bool) (pending src : Source)
    (accept : StableGoal.Result c goal args before first pending src → Except ε (Option α))
    (ok : scanFromSource find oracle reject strategy gate index before first pending src accept =
      .ok (some answer)) : ∃ data, accept data = .ok (some answer) := by
  rw [scanFromSource.eq_def] at ok
  revert accept ok
  cases srcEq : src with
  | nil =>
    intro accept ok
    obtain ⟨b,_,hit⟩ := ContextSearch.tryChoices_some _ _ ok
    exact ⟨.eof b,hit⟩
  | cons hd tl =>
    intro accept ok
    cases query : StableGoal.select find oracle before first (hd :: tl) with
    | error => simp [query,Bind.bind,Except.bind] at ok
    | ok choice =>
      cases choice with
      | none => simp [query,Bind.bind,Except.bind,pure,Except.pure] at ok
      | some old =>
        simp only [query,Bind.bind,Except.bind] at ok
        cases tr : old.skip with
        | isTrue skip =>
          rw [tr] at ok
          obtain ⟨data,hit⟩ := scanned find oracle reject strategy gate index before false
            (pending ++ old.chunk) old.rest (fun result => accept (.discard old.valid skip result)) ok
          exact ⟨_,hit⟩
        | isFalse keep =>
          rw [tr] at ok
          obtain ⟨ins,_,chosen⟩ := ContextSearch.tryChoices_some _ _ ok
          by_cases blocked : (ins && !gate before) = true
          · simp [blocked,pure,Except.pure] at chosen
          simp only [blocked] at chosen
          cases eq : StableGoal.choose find oracle reject pending old keep ins with
          | error => simp [eq] at chosen
          | ok out =>
            cases out with
            | none => simp [eq,pure,Except.pure] at chosen
            | some pick =>
              simp only [eq] at chosen
              obtain ⟨data,hit⟩ := scanned find oracle reject strategy gate (index+1)
                (before ++ emitTokens ins (pick.read.token pending)) false [] pick.read.rest
                (fun result => accept (.emit ins pick.read.valid pick.probe pick.keep result)) chosen
              exact ⟨_,hit⟩
termination_by src.length
decreasing_by
  all_goals subst src; first | exact pick.read.progress | exact old.progress

end Ecma262.Grammar.Chart.Slash
