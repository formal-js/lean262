module

public import Ecma262.Grammar.Chart.LexicalFailure
public import Ecma262.Grammar.Chart.Source

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Combined.Shared
open ASI StableGoal LexicalFailure
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Config} {goal : NT} {args : List Argument}
    {before : Stream} {first : Bool} {pending src chunk rest : Source}
    {α : Type} {skip : Decidable (trivia c src rest)}
    {fuel : Nat} {syn : LexicalAudit.syntactic goal = true}

private theorem certified (clean : TemplateContext.clean before)
    (same : fixed c goal first src)
    (step : Longest c (chooseGoal first false false) src chunk rest) :
    ∃ r t, lexicalContext c goal args before first r t ∧
      Longest c (chooseGoal first r t) src chunk rest := by
  rcases Bool.or_eq_true_iff.mp same with ordinary|brace
  · exact certify (independent_comment ordinary) step
  obtain ⟨head,exterior⟩ := Bool.and_eq_true_iff.mp brace
  exact (partialGoal (args := args) false false
    (fun h => by rw [h] at head; contradiction)
    (fun _ => iff_of_false (by decide) (TemplateContext.no_continuation exterior clean))).valid step

/-- On a fixed input element the contextual scanner performs the
identical lookup, even in the special exterior right-brace case. -/
private theorem selected (clean : TemplateContext.clean before)
    (same : fixed c goal first src)
    {step : Longest c (chooseGoal first false false) src chunk rest}
    (hit : fastLongest (lookup c fuel) (chooseGoal first false false) src =
      .ok (.found chunk rest step skip)) :
    StableGoal.select (lookup c fuel) (selectContext c goal args syn fuel)
      before first src = .ok (some ⟨chunk,rest,skip,certified clean same step⟩) := by
  unfold StableGoal.select
  split
  · simp only [hit,Bind.bind,Except.bind];rfl
  rename_i active
  have brace := (Bool.or_eq_true_iff.mp same).resolve_left active
  obtain ⟨head,exterior⟩ := Bool.and_eq_true_iff.mp brace
  have right := beq_iff_eq.mp head
  have notSlash : some (125 : CodePoint) ≠ some 47 := by decide
  have later : first = false := by
    cases first <;> first | rfl | exact False.elim (active rfl)
  subst first
  simp only [selectContext,selectAt,Bool.false_eq_true,↓reduceDIte,notSlash,right,
    exterior,clean_absent clean,Bool.and_self,Bind.bind,Except.bind,pure,Except.pure,partialGoal]
  rw [hit]

/-- The two branch results represent the exact old evaluations.
A blocked suffix refutes all insertion histories. Otherwise the cached
answer includes even an inconclusive search error. -/
private inductive Run (dead : Bool) (normal : α)
  | blocked (yes : dead = true)
  | live (answer : α) (openPath : dead = false)
      (exactResult : normal = answer)

private theorem scan_next {n : Nat} {hd : CodePoint} {tl : Source}
    (same : fixed c goal first (hd :: tl))
    {step : Longest c (chooseGoal first false false) (hd :: tl) chunk rest}
    {skip : Decidable (trivia c (hd :: tl) rest)}
    (hit : fastLongest (lookup c fuel) (chooseGoal first false false) (hd :: tl) =
      .ok (.found chunk rest step skip)) (safe : chunk.head? != some 96) :
    (LexicalFailure.scan (lookup c fuel) goal args (n+1) first (hd :: tl)).isSome =
    (LexicalFailure.scan (lookup c fuel) goal args n false rest).isSome := by
  simp only [LexicalFailure.scan,List.cons_ne_nil,↓reduceDIte,same,hit,safe]
  cases LexicalFailure.scan (lookup c fuel) goal args n false rest <;> rfl

private abbrev Response (α : Type) := Except CheckFailure (Option α)

private abbrev original (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool) :=
  @StableGoal.scanFromSource c goal args CheckFailure α (lookup c fuel)
    (selectContext c goal args syn fuel) reject .guided gate

/-- Ordinary backtracking at an inserted semicolon. For the copy
choice, this is definitionally just the uninserted continuation. -/
private def branch (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool)
    (index : Nat) (old : Found c goal args before first src)
    (keep : ¬ trivia c src old.rest)
    (accept : StableGoal.Result c goal args before first pending src → Response α)
    (ins : Bool) : Except CheckFailure (Option α) := do
  if ins && !gate before then return none
  let some chosen ← choose (lookup c fuel) (selectContext c goal args syn fuel)
      reject pending old keep ins | return none
  let token := chosen.read.token pending
  original syn fuel reject gate (index + 1) (before ++ emitTokens ins token) false []
    chosen.read.rest (fun result => accept (.emit ins chosen.read.valid chosen.probe chosen.keep result))

/-- Use the already-computed copy result in the same list of choices.
If that result is an error, a later ASI path may still succeed. -/
private def resume (old : Found c goal args before first src) (pending : Source) (index : Nat)
    (attempt : Bool → Response α) (copy : Response α) : Response α :=
  match copy with
  | .ok (some _) => copy
  | _ =>
    ContextSearch.tryChoices (fun ins => if ins then attempt true else copy)
      (InsertionStrategy.guided index before (some (old.token pending)))

private theorem resume_eq (old : Found c goal args before first src) (pending : Source)
    (index : Nat) (attempt : Bool → Response α) {copy : Response α}
    (cached : attempt false = copy) :
    resume old pending index attempt copy =
      ContextSearch.tryChoices attempt (InsertionStrategy.guided index before (some (old.token pending))) := by
  have eq : (fun ins => if ins then attempt true else copy) = attempt := by
    funext ins
    cases ins
    · exact cached.symm
    rfl
  unfold resume
  split
  · simp only [InsertionStrategy.guided]
    split <;> simp only [ContextSearch.tryChoices,cached]
  · rw [eq]

private theorem continued {hd : CodePoint} {tl : Source}
    (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool)
    (index : Nat) (old : Found c goal args before first (hd :: tl))
    (keep : ¬ trivia c (hd :: tl) old.rest)
    (accept : StableGoal.Result c goal args before first pending (hd :: tl) → Response α)
    (query : StableGoal.select (lookup c fuel) (selectContext c goal args syn fuel)
      before first (hd :: tl) = .ok (some old)) (tag : old.skip = .isFalse keep)
    {copy : Response α}
    (cached : original syn fuel reject gate (index+1) (before ++ emitTokens false (old.token pending))
      false [] old.rest (fun result => accept (.emit (before := before) (pending := pending)
        false old.valid (fun h => Bool.noConfusion h) keep result)) = copy) :
    original syn fuel reject gate index before first pending (hd :: tl) accept =
      resume old pending index (branch syn fuel reject gate index old keep accept) copy := by
  rw [resume_eq _ _ _ _ (show branch syn fuel reject gate index old keep accept false = copy from cached)]
  unfold original
  rw [StableGoal.scanFromSource]
  simp only [query,Bind.bind,Except.bind,tag]
  apply congrArg (fun f => ContextSearch.tryChoices f _)
  funext ins
  unfold branch original
  split
  · rfl
  cases choose (lookup c fuel) (selectContext c goal args syn fuel) reject pending old keep ins with
  | error => rfl
  | ok answer => cases answer <;> rfl

/-- The normal continuation takes the prefix only *after* the fixed
input elements have been checked. In particular a late fatal lexical
failure does not build all the preceding syntactic token prefixes. -/
private abbrev Continue (α : Type) (c : Config) (goal : NT) (args : List Argument)
    (first : Bool) (src : Source) :=
  Nat → (rev : Stream) → (pending : Source) → TemplateContext.clean rev.reverse = true →
    (StableGoal.Result c goal args rev.reverse first pending src → Response α) → Response α

private def normal (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool)
    (first : Bool) (src : Source) : Continue α c goal args first src :=
  fun index before pending _ accept =>
    original syn fuel reject gate index before.reverse first pending src accept

/-- Reassociate the dependent continuation without allocating the forward
prefix. The reverse history shares one list cell for each copied token. -/
private def copied (next : Continue α c goal args false rest) (i : Nat)
    (rev : Stream) (t : Token) (clean : TemplateContext.clean (rev.reverse ++ [t]) = true)
    (accept : StableGoal.Result c goal args (rev.reverse ++ [t]) false [] rest → Response α) :
    Response α := by
  rw [← List.reverse_cons] at clean accept
  exact next i (t::rev) [] clean accept

private theorem copied_eq (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool)
    (i : Nat) (rev : Stream) (t : Token) (clean : TemplateContext.clean (rev.reverse ++ [t]) = true)
    (accept : StableGoal.Result c goal args (rev.reverse ++ [t]) false [] rest → Response α) :
    copied (normal syn fuel reject gate false rest) i rev t clean accept =
    original syn fuel reject gate i (rev.reverse ++ [t]) false [] rest accept := by
  have move (a b : Stream) (e : a = b)
      (k : StableGoal.Result c goal args b false [] rest → Response α) :
      original syn fuel reject gate i a false [] rest
        (cast (congrArg (fun ts => StableGoal.Result c goal args ts false [] rest → Response α) e.symm) k) =
      original syn fuel reject gate i b false [] rest k := by cases e; rfl
  exact move (t :: rev).reverse _ List.reverse_cons accept

private def resumeRev (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool)
    (index : Nat) (rev : Stream) (old : Found c goal args rev.reverse first src)
    (keep : ¬ trivia c src old.rest)
    (accept : StableGoal.Result c goal args rev.reverse first pending src → Response α)
    (copy : Response α) : Response α :=
  match copy with
  | .ok (some _) => copy
  | _ => resume old pending index (branch syn fuel reject gate index old keep accept) copy

private theorem resumeRev_eq (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool)
    (index : Nat) (rev : Stream) (old : Found c goal args rev.reverse first src)
    (keep : ¬ trivia c src old.rest)
    (accept : StableGoal.Result c goal args rev.reverse first pending src → Response α)
    (copy : Response α) :
    resumeRev syn fuel reject gate index rev old keep accept copy =
    resume old pending index (branch syn fuel reject gate index old keep accept) copy := by
  unfold resumeRev
  split <;> rfl

private def prepend (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool)
    (same : fixed c goal first src)
    (step : Longest c (chooseGoal first false false) src chunk rest)
    (tr : Decidable (trivia c src rest)) (safe : chunk.head? != some 96)
    (next : Continue α c goal args false rest) : Continue α c goal args first src :=
  fun index rev pending clean accept =>
    let old : Found c goal args rev.reverse first src :=
      ⟨chunk,rest,tr,certified clean same step⟩
    match tr with
    | .isTrue skip =>
      next index rev (pending ++ chunk) clean (fun result => accept (.discard old.valid skip result))
    | .isFalse keep =>
      let copy := copied next (index+1) rev (old.token pending)
        (emitted (chunk := chunk) clean safe false pending)
        (fun result => accept (.emit (before := rev.reverse) (pending := pending)
          false old.valid (fun h => Bool.noConfusion h) keep result))
      resumeRev syn fuel reject gate index rev old keep accept copy

private theorem prepend_eq {hd : CodePoint} {tl : Source}
    (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool)
    (same : fixed c goal first (hd :: tl))
    {step : Longest c (chooseGoal first false false) (hd :: tl) chunk rest}
    {tr : Decidable (trivia c (hd :: tl) rest)}
    (hit : fastLongest (lookup c fuel) (chooseGoal first false false) (hd :: tl) =
      .ok (.found chunk rest step tr)) (safe : chunk.head? != some 96) :
    normal (α := α) syn fuel reject gate first (hd :: tl) =
      prepend syn fuel reject gate same step tr safe (normal syn fuel reject gate false rest) := by
  funext index rev pending clean accept
  cases tr with
  | isTrue skip =>
    unfold normal original
    rw [StableGoal.scanFromSource]
    simp only [selected (syn := syn) clean same hit,Bind.bind,Except.bind]
    rfl
  | isFalse keep =>
    simp only [prepend,resumeRev_eq]
    exact continued (syn := syn) (fuel := fuel) reject gate index
      ⟨chunk,rest,.isFalse keep,certified clean same step⟩ keep accept
      (selected clean same hit) rfl (copied_eq reject gate _ _ _ _ _).symm

/-- Follow the fixed part of the lexical-rejection check and the
copy-first branch together. A fatal lexical failure unwinds past every
possible insertion. At the first ambiguous position the regular
contextual scanner takes over, with the complete prefix and trivia. -/
private def fused (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool)
    (n : Nat) (first : Bool) (src : Source) :
    Run (LexicalFailure.scan (lookup c fuel) goal args n first src).isSome
      (normal (α := α) syn fuel reject gate first src) :=
  match n,src with
  | 0,_ => .live _ rfl rfl
  | _+1,[] => .live _ rfl rfl
  | n+1,hd :: tl =>
    if same : fixed c goal first (hd :: tl) then
      match hit : fastLongest (lookup c fuel) (chooseGoal first false false) (hd :: tl) with
      | .error _ => .live _ (by simp [LexicalFailure.scan,same,hit]) rfl
      | .ok (.none _) => .blocked (by simp [LexicalFailure.scan,same,hit])
      | .ok (.found chunk rest step tr) =>
        if safe : chunk.head? != some 96 then
          have phase := scan_next (args := args) (n := n) same hit safe
          match fused syn fuel reject gate n false rest with
          | .blocked yes => .blocked (phase.trans yes)
          | .live next ok eq =>
            .live (prepend syn fuel reject gate same step tr safe next)
              (phase.trans ok) (by rw [←eq]; exact prepend_eq reject gate same hit safe)
        else .live _ (by simp [LexicalFailure.scan,same,hit,safe]) rfl
    else .live _ (by simp [LexicalFailure.scan,same]) rfl
termination_by structural n

def run (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool)
    (src : Source) (accept : FastContextual c goal args src → Except CheckFailure (Option α)) :
    Except CheckFailure (Option α) :=
  match fused (α := α) syn fuel reject gate src.length (goal == .Script || goal == .Module) src with
  | .blocked _ => .ok none
  | .live proceed _ _ => proceed 0 [] [] rfl accept

/-- Equality of executable results, including search failures and
the exact successful candidate, for arbitrary continuation and gate. -/
theorem run_eq (syn : LexicalAudit.syntactic goal = true) (fuel : Nat)
    (reject : RejectOracle c goal args CheckFailure) (gate : Stream → Bool)
    (src : Source) (accept : FastContextual c goal args src → Except CheckFailure (Option α)) :
    run syn fuel reject gate src accept =
      match LexicalFailure.reject c goal args src fuel with
      | some _ => .ok none
      | none => searchContextualFast (lookup c fuel) (selectContext c goal args syn fuel)
          src accept .guided reject gate := by
  rw [run,LexicalFailure.reject]
  cases fused (α := α) syn fuel reject gate src.length (goal == .Script || goal == .Module) src with
  | blocked yes =>
    simp only
    cases h : LexicalFailure.scan (lookup c fuel) goal args src.length
        (goal == .Script || goal == .Module) src
    · rw [h] at yes; contradiction
    rfl
  | live next ok eq =>
    subst next
    simp only
    cases h : LexicalFailure.scan (lookup c fuel) goal args src.length
        (goal == .Script || goal == .Module) src
    · rfl
    rw [h] at ok; contradiction

end Ecma262.Grammar.Chart.Combined.Shared
