module

public import Ecma262.Grammar.ParseText

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar

namespace ParseFailure
open ASI

/-- The lexical cursor carries both the already augmented prefix (for
choosing the lexical goal) and the actual consumed tokens. The latter
and the mask are used at EOF for checking each possible grammar tree. -/
structure Cursor where
  source : Source
  first : Bool
  pending : Source := []
  before : Stream := []
  original : Stream := []
  mask : List Bool := []

def start (goal : NT) (source : Source) : Cursor :=
  {source,first := goal == .Script || goal == .Module}

def Cursor.skip (s : Cursor) (chunk rest : Source) : Cursor :=
  {s with source := rest, first := false, pending := s.pending ++ chunk}

def Cursor.emit (s : Cursor) (inserted : Bool) (chunk rest : Source) : Cursor :=
  let token : Token := ⟨chunk,containsLT s.pending,s.pending⟩
  {source := rest, first := false, before := s.before ++ emitTokens inserted token,
   original := s.original ++ [token], mask := s.mask ++ emitMask inserted}

/-- Exactly one discarded input element or one emitted token, with
the original lexical probe required when a semicolon precedes it. -/
inductive Move (c : Config) (goal : NT) (args : List Argument) (s : Cursor) : Cursor → Prop
  | discard (ctx : lexicalContext c goal args s.before s.first r tail)
      (step : Longest c (chooseGoal s.first r tail) s.source chunk rest)
      (skip : trivia c s.source rest) : Move c goal args s (s.skip chunk rest)
  | emit (ctx : lexicalContext c goal args (whenInserted inserted s.before) s.first r tail)
      (probe : inserted = true →
        lookaheadAtInsertion c goal args s.before s.first s.pending s.source chunk)
      (step : Longest c (chooseGoal s.first r tail) s.source chunk rest)
      (keep : ¬ trivia c s.source rest) : Move c goal args s (s.emit inserted chunk rest)

theorem shorter (step : Longest c g source chunk rest) : rest.length < source.length := by
  have := List.length_pos_iff.mpr step.nonempty
  rw [step.parts,List.length_append]
  omega

theorem Move.shorter (move : Move c goal args s t) : t.source.length < s.source.length := by
  cases move with
  | discard _ step _ | emit _ _ step _ => exact ParseFailure.shorter step

theorem same_chunk
    (a : lexicalContext c goal args before first r₁ t₁)
    (b : lexicalContext c goal args before first r₂ t₂)
    (x : Longest c (chooseGoal first r₁ t₁) src xs tail)
    (y : Longest c (chooseGoal first r₂ t₂) src ys rest) :
    xs = ys ∧ tail = rest := by
  rw [lexicalContext.unique a b] at x
  exact x.unique y

/-- Each cursor has at most two distinct successor cursors. Trivia and a
copied token use the same deterministic lexical goal and are mutually
exclusive. An insertion can rescan under a different lexical goal. -/
def insertedAt (s t : Cursor) := t.mask.length == s.mask.length + 2

theorem Move.unique (a : Move c goal args s u) (b : Move c goal args s v)
    (same : insertedAt s u = insertedAt s v) : u = v := by
  cases a with
  | discard ctx x skip =>
    cases b with
    | discard ctx' y _ =>
      obtain ⟨rfl,rfl⟩ := same_chunk ctx ctx' x y
      rfl
    | @emit inserted _ _ _ _ ctx' _ y keep =>
      cases inserted with
      | false =>
        obtain ⟨rfl,rfl⟩ := same_chunk ctx ctx' x y
        exact False.elim (keep skip)
      | true => simp [insertedAt,Cursor.skip,Cursor.emit,emitMask] at same
  | @emit inserted _ _ _ _ ctx _ x keep =>
    cases b with
    | discard ctx' y skip =>
      cases inserted with
      | false =>
        obtain ⟨rfl,rfl⟩ := same_chunk ctx ctx' x y
        exact False.elim (keep skip)
      | true => simp [insertedAt,Cursor.skip,Cursor.emit,emitMask] at same
    | @emit inserted' _ _ _ _ ctx' _ y _ =>
      have eq : inserted = inserted' := by
        cases inserted <;> cases inserted' <;>
          simp [insertedAt,Cursor.emit,emitMask] at same ⊢
      subst inserted'
      obtain ⟨rfl,rfl⟩ := same_chunk ctx ctx' x y
      rfl

theorem Move.atMostTwo (a : Move c goal args s x) (b : Move c goal args s y)
    (d : Move c goal args s z) : x = y ∨ x = z ∨ y = z := by
  by_cases first : insertedAt s x = insertedAt s y
  · exact .inl (a.unique b first)
  by_cases second : insertedAt s x = insertedAt s z
  · exact .inr (.inl (a.unique d second))
  refine .inr (.inr (b.unique d ?_))
  cases hx : insertedAt s x <;> cases hy : insertedAt s y <;>
    cases hz : insertedAt s z <;> simp_all

/-- Replay the mask. A legal ASI derivation forces exactly this stream,
so rejection at a leaf need not quantify over arbitrary insertions. -/
def replay (original : Stream) : List Bool → Stream
  | [] => []
  | true :: marks => semi :: replay original marks
  | false :: marks =>
    match original with
    | [] => []
    | t :: ts => t :: replay ts marks

theorem replay_steps (steps : Steps c goal args before original output marks rs) :
    replay original marks = output := by
  induction steps <;> simp_all [replay]

/-- A leaf may fail because the grammar has no derivation, or because
each derivation makes one of the proposed insertions or copies illegal.
In particular, roles are recomputed from each individual derivation. -/
def Blocked (c : Config) (goal : NT) (args : List Argument)
    (original : Stream) (mask : List Bool) : Prop :=
  ∀ parse : Parse c goal args (replay original mask),
    ¬ Steps c goal args [] original (replay original mask) mask (roles .other parse)

/-- A negative certificate exhausts every permitted lexical move. All
branches strictly consume source. At EOF check the unmodified candidate
and the only remaining possible insertion. -/
inductive Dead (c : Config) (goal : NT) (args : List Argument) : Cursor → Prop
  | eof (endOfInput : s.source = [])
      (plain : Blocked c goal args s.original s.mask)
      (extra : Blocked c goal args s.original (s.mask ++ [true])) :
      Dead c goal args s
  | next (nonempty : s.source ≠ [])
      (all : ∀ t, Move c goal args s t → Dead c goal args t) :
      Dead c goal args s

/-- A successful continuation need not be translatable or even pass
early errors. Covers are still part of the primary syntactic grammar. -/
def Finishes (c : Config) (goal : NT) (args : List Argument) (s : Cursor) : Prop :=
  ∃ gs original masks output, ∃ parse : Parse c goal args output,
    Lexed c goal args s.before s.first s.pending gs s.source original masks ∧
    Steps c goal args [] (s.original ++ original) output (s.mask ++ masks) (roles .other parse)

theorem Move.prepend (move : Move c goal args s t) (success : Finishes c goal args t) :
    Finishes c goal args s := by
  obtain ⟨gs,ts,ms,out,p,lex,steps⟩ := success
  cases move with
  | discard ctx longest skip =>
    exact ⟨_,_,_,_,p,.discard ctx longest skip lex,steps⟩
  | emit ctx probe longest keep =>
    refine ⟨_,_,_,_,p,.emit ctx probe longest keep lex,?_⟩
    simpa only [Cursor.emit,List.append_assoc,List.singleton_append] using steps

theorem Finishes.advance (success : Finishes c goal args s) (more : s.source ≠ []) :
    ∃ t, Move c goal args s t ∧ Finishes c goal args t := by
  obtain ⟨gs,ts,ms,out,p,lex,steps⟩ := success
  generalize eq : s.source = source at lex
  cases lex with
  | eof => exact False.elim (more eq)
  | discard ctx longest skip tail =>
    rw [← eq] at longest skip
    exact ⟨_,.discard ctx longest skip,_,_,_,_,p,tail,steps⟩
  | emit ctx probe longest keep tail =>
    rw [← eq] at probe longest keep
    refine ⟨_,.emit ctx probe longest keep,_,_,_,_,p,tail,?_⟩
    simpa only [Cursor.emit,List.append_assoc,List.singleton_append] using steps

theorem Blocked.reject (blocked : Blocked c goal args original mask)
    (parse : Parse c goal args output)
    (steps : Steps c goal args [] original output mask (roles .other parse)) : False := by
  have eq := replay_steps steps
  subst output
  exact blocked parse steps

theorem Dead.sound (cert : Dead c goal args s) : ¬ Finishes c goal args s := by
  induction cert with
  | next more _ ih =>
    intro success
    obtain ⟨t,move,rest⟩ := success.advance more
    exact ih t move rest
  | eof ended plain extra =>
    rintro ⟨gs,ts,ms,out,p,lex,steps⟩
    rw [ended] at lex
    cases lex with
    | discard _ longest _ _ | emit _ _ longest _ _ => exact Nat.not_lt_zero _ (shorter longest)
    | eof optional =>
      simp only [List.append_nil] at steps
      rcases optional with rfl | rfl
      · rw [List.append_nil] at steps
        exact plain.reject p steps
      · exact extra.reject p steps

theorem Dead.complete {c : Config} {goal : NT} {args : List Argument} {s : Cursor}
    (impossible : ¬ Finishes c goal args s) : Dead c goal args s := by
  by_cases ended : s.source = []
  · refine .eof ended ?_ ?_
    · intro parse steps
      apply impossible
      refine ⟨[],[],[],_,parse,?_,?_⟩
      · rw [ended]; exact .eof (.inl rfl)
      · simpa only [List.append_nil] using steps
    · intro parse steps
      apply impossible
      refine ⟨[],[],[true],_,parse,?_,?_⟩
      · rw [ended]; exact .eof (.inr rfl)
      · simpa only [List.append_nil] using steps
  · refine .next ended ?_
    intro t move
    exact Dead.complete (fun success => impossible (move.prepend success))
termination_by s.source.length
decreasing_by exact move.shorter

theorem finishes_iff :
    Finishes c goal args (start goal source) ↔ ∃ tree, TextDerivation c goal args source tree := by
  constructor
  · rintro ⟨gs,ts,ms,out,p,lex,steps⟩
    exact ⟨_,.asi (.parsed lex p steps .unchanged)⟩
  · rintro ⟨_,⟨⟨lex,p,steps,_⟩⟩⟩
    exact ⟨_,_,_,_,p,lex,steps⟩

end ParseFailure

/-- Exact failure of lexing, automatic semicolon insertion and primary
grammar recognition. A supplemental or other early error is separate. -/
def ParseFailure (c : Config) (goal : NT) (args : List Argument) (source : Source) : Prop :=
  ParseFailure.Dead c goal args (ParseFailure.start goal source)

theorem ParseFailure.iff_no_tree :
    ParseFailure c goal args source ↔ ¬ ∃ tree, TextDerivation c goal args source tree :=
  ⟨fun bad success => bad.sound (finishes_iff.mpr success),
   fun bad => Dead.complete (fun success => bad (finishes_iff.mp success))⟩

theorem ParseFailure.of_cannotParse (bad : cannotParse c goal args source) :
    ParseFailure c goal args source :=
  iff_no_tree.mpr fun ⟨_,p⟩ => p.excludes_rejection bad

theorem TextDerivation.excludes_failure (p : TextDerivation c goal args source tree) :
    ¬ ParseFailure c goal args source :=
  fun bad => ParseFailure.iff_no_tree.mp bad ⟨_,p⟩

end Ecma262.Grammar
