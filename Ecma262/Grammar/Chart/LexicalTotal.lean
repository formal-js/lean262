module

public import Ecma262.Grammar.Chart.LexicalTotal.Walk
public import Ecma262.Grammar.Chart.Lexer
public import Ecma262.Grammar.Chart.Prefix

@[expose] public section

namespace Ecma262.Grammar.Chart

namespace LexicalTotal

/-- Count code points in a lexical query and include the token bodies
in a syntactic query. The bound applies to every right-hand side,
regardless of flags, lookahead, or which endpoint the caller wants. -/
def bound (q : Query) : Nat :=
  40 * Rank.size (Rank.lexical q.nt) q.src + Rank.level q.nt + 1

theorem sufficient {c : Config} (q : Query) (mem : r ∈ productions c q.nt)
    (d : D c q.env r.rhs q.src rest) : Rank.height d ≤ bound q := by
  have mode : (!Rank.lexical q.nt || Rank.lexical q.nt) = true :=
    by cases Rank.lexical q.nt <;> rfl
  obtain ⟨safe,_,small,low⟩ := Rank.bounds mode mem
  have := Rank.bounded d safe small
  unfold bound
  omega

theorem complete (row : Row c q (bound q)) : Covers c q row.val := by
  rintro ρ nt args ts rest rfl d
  cases d with
  | @call _ r _ _ part mid _ _ mem enabled sub checked next =>
    cases next
    let key : Query := ⟨nt,bindArgs c ρ args,part ++ rest⟩
    exact row.property r mem rest ⟨enabled,part,rfl,checked,sub,sufficient key mem sub⟩

/-- A total decision by structural recursion. The height certificate
proves that no derivation can have been lost at the base case. -/
def rows (c : Config) (q : Query) : {xs : List (Reply c q) // Covers c q xs} :=
  let row := ((query (walk c (bound q)) q).run {}).1
  ⟨row.val,complete row⟩

/-- Retry an exhausted work list once using the number of nonterminals
and potential input intervals as a size estimate. It need not bound
chart actions. The independent height proof still handles exhaustion. -/
def attempt {α : Type} (q : Query) (budget : Nat) (run : Nat → Except CheckFailure α) :
    Except CheckFailure α :=
  match run budget with
  | .error .exhausted =>
    let positions := Rank.size (Rank.lexical q.nt) q.src + 1
    let estimate := (NT.ClassControlLetter.ctorIdx + 1) * positions^2
    if budget < estimate then run estimate else .error .exhausted
  | result => result

end LexicalTotal

/-- Use the ordinary verified chart when possible. Its budget controls
the optimization only. A failed chart check reroutes the same query to
the independent total search. -/
def totalRows (c : Config) (fastFuel : Nat) (q : Query) :
    {xs : List (Reply c q) // Covers c q xs} :=
  match LexicalTotal.attempt q fastFuel (fun n => lookup c n q) with
  | .ok row => row
  | .error _ => LexicalTotal.rows c q

def totalLookup (c : Config) (fastFuel : Nat := 200000) : Lookup c Empty :=
  fun q => .ok (totalRows c fastFuel q)

/-- Keep construction of a shared table separate from repeated calls
to its lookup function. Missing rows are solved independently. -/
structure TotalCache (c : Config) where
  find : Lookup c Empty

def totalCache (c : Config) (q : Query) (fastFuel : Nat := 200000) : TotalCache c :=
  match LexicalTotal.attempt q fastFuel (cache c q) with
  | .error _ => ⟨totalLookup c fastFuel⟩
  | .ok fast => ⟨fun key =>
      match fast key with
      | .ok row => .ok row
      | .error _ => .ok (LexicalTotal.rows c key)⟩

def unexceptional {α : Type} : Except Empty α → α
  | .ok x => x
  | .error absent => nomatch absent

def totalDerive (c : Config) (ρ : Env) (body : List Atom) (ts rest : Stream)
    (fastFuel : Nat := 200000) : Decidable (Derives c ρ body ts rest) :=
  unexceptional (derive (totalLookup c fastFuel) ρ body ts rest)

def totalLongest (c : Config) (g : Goal) (src : Source) (fastFuel : Nat := 200000) :
    Lexeme c g src :=
  unexceptional (longest (totalLookup c fastFuel) g src)

def totalScan (c : Config) (contexts : Contexts) (src : Source) (fastFuel : Nat := 200000) :
    Scanned c true [] contexts src :=
  unexceptional (scan (totalLookup c fastFuel) contexts src)

theorem firstComplete_of_member {c : Config} {nt : NT} {args : List Argument} {ts : Stream}
    (rows : List (Reply c ⟨nt,bindArgs c (fun _ => false) args,ts⟩))
    (has : ∃ row ∈ rows, row.rest = []) :
    ∃ d : Parse c nt args ts, firstComplete (ρ := fun _ => false) (args := args) rows = .ok d := by
  induction rows with
  | nil => simp at has
  | cons a rest ih =>
    rw [firstComplete]
    split
    · exact ⟨_,rfl⟩
    · apply ih
      obtain ⟨b,mem,ok⟩ := has
      rcases List.mem_cons.mp mem with rfl|tail
      · contradiction
      · exact ⟨b,tail,ok⟩

/-- Primary grammar recognition over the supplied token stream only.
Callers still check supplemental grammars, contextual scanning, ASI,
and early errors before certifying a source program. -/
def totalParse (c : Config) (nt : NT) (args : List Argument) (ts : Stream)
    (fastFuel : Nat := 200000) :
    {d : Option (Parse c nt args ts) // d.isSome = true ↔ Nonempty (Parse c nt args ts)} :=
  let rows := totalRows c fastFuel ⟨nt,bindArgs c (fun _ => false) args,ts⟩
  match found : firstComplete (ρ := fun _ => false) (args := args) rows.val with
  | .ok d => ⟨some d,⟨fun _ => ⟨d⟩,fun _ => rfl⟩⟩
  | .error _ => ⟨none,by
      refine ⟨by intro h; contradiction, ?_⟩
      rintro ⟨d⟩
      obtain ⟨_,ok⟩ := firstComplete_of_member (args := args) rows.val
        (rows.property _ _ _ _ _ rfl d)
      rw [found] at ok
      contradiction⟩

end Ecma262.Grammar.Chart
