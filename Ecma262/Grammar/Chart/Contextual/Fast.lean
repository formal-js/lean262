module

public import Ecma262.Grammar.TokenAudit.FastNumeric
public import Ecma262.Grammar.Chart.SingleExpression.Lexeme
public import Ecma262.Grammar.TokenAudit.FastPunctuation
public import Ecma262.Grammar.TriviaAudit.WebSpace.Coverage
public import Ecma262.Grammar.TokenAudit.FastString
public import Ecma262.Grammar.TokenAudit.EscapedIdentifier.Lexeme
public import Ecma262.Grammar.Chart.Contextual.Unique
public import Ecma262.Grammar.Chart.StableGoal

@[expose] public section

namespace Ecma262.Grammar.Chart
open ASI

variable {c : Config} {goal : NT} {args : List Argument} {ε α : Type}
  {before : Stream} {first : Bool} {pending src : Source}

/-- Each scanner certifies Longest and determines whether the matched
element is trivia. Remaining inputs use the ordinary lexical chart. -/
def fastLongest (find : Lookup c ε) (g : Goal) (source : Source) :
    Except ε (Lexeme c g source) :=
  match TriviaAudit.fastTrivia c g source <|> TokenAudit.fullIdentifierFast c g source <|>
      TokenAudit.stringFast c g source <|> TokenAudit.punctuationFast c g source with
  | some hit => .ok hit
  | none => TokenAudit.FastNumeric.orChart find g source

abbrev FastContextual (c : Config) (goal : NT) (args : List Argument) (src : Source) :=
  StableGoal.Result c goal args [] (goal == .Script || goal == .Module) [] src

namespace StableGoal

/-- Independence of the permitted regexp and template bits at this
position. Initial input elements have the same goal for all choices. -/
abbrev Independent (c : Config) (first : Bool) (src : Source) :=
  ∀ {r t chunk rest}, Longest c (chooseGoal first r t) src chunk rest →
    ∀ r' t', Longest c (chooseGoal first r' t') src chunk rest

theorem independent (ok : first || stable src) : Independent c first src := by
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · subst first
    exact fun step _ _ => step
  · exact fun step r t => StableGoal.longest h step r t

theorem independent_comment (ok : first || stable src ||
      (TriviaAudit.fastTrivia c (chooseGoal first false false) src).isSome) :
    Independent c first src := by
  rcases Bool.or_eq_true_iff.mp ok with ordinary|sure
  · exact independent ordinary
  · exact TriviaAudit.independent_of_fastTrivia sure

theorem certify (ok : Independent c first src)
    (step : Longest c (chooseGoal first r t) src chunk rest) :
    ∃ re tail, lexicalContext c goal args before first re tail ∧
      Longest c (chooseGoal first re tail) src chunk rest := by
  obtain ⟨re,tail,ctx⟩ := context c goal args before first
  exact ⟨re,tail,ctx,ok step re tail⟩

theorem Found.progress (found : Found c goal args before first src) :
    found.rest.length < src.length := by
  obtain ⟨_,_,_,step⟩ := found.valid
  exact ContextSearch.progress step

def Found.token (found : Found c goal args before first src) (pending : Source) : Token :=
  ⟨found.chunk,containsLT pending,pending⟩

theorem Found.probe (old : Found c goal args before first src) (keep : ¬trivia c src old.rest)
    (same : old.chunk = text ∨ ∀ suffix, ¬allowed c goal args before (old.token pending) suffix) :
    lookaheadAtInsertion c goal args before first pending src text := by
  obtain ⟨r,t,ctx,step⟩ := old.valid
  exact ⟨r,t,old.chunk,old.rest,ctx,step,keep,same⟩

def Found.shift (old : Found c goal args before first src) (after : Stream)
    (ok : Independent c first src) : Found c goal args after first src :=
  ⟨old.chunk,old.rest,old.skip,by
    obtain ⟨_,_,_,step⟩ := old.valid
    exact certify ok step⟩

/-- One chart lookup for a stable position. This path does not run the
prefix oracle or compute either of its two bits. -/
def select (lookup : Lookup c ε)
    (oracle : StableGoal.Oracle c goal args ε) (before : Stream) (first : Bool) (src : Source) :
    Except ε (Option (Found c goal args before first src)) := do
  if ok : first || stable src ||
      (TriviaAudit.fastTrivia c (chooseGoal first false false) src).isSome then
    match ← Chart.fastLongest lookup (chooseGoal first false false) src with
    | .none _ => return none
    | .found chunk rest step skip =>
      return some ⟨chunk,rest,skip,certify (independent_comment ok) step⟩
  else
    let ctx ← oracle before first src
    match ← Chart.fastLongest lookup ctx.g src with
    | .none _ => return none
    | .found chunk rest step skip => return some ⟨chunk,rest,skip,ctx.valid step⟩

structure Next (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) (pending src : Source) (inserted : Bool) where
  read : Found c goal args (whenInserted inserted before) first src
  keep : ¬trivia c src read.rest
  probe : inserted = true → lookaheadAtInsertion c goal args before first pending src read.chunk

/-- On insertion at a stable position, even the second lexical chart
lookup can be omitted. At a slash or right brace, check the old token
against the original context before emitting a differently spelled one. -/
def rescan (lookup : Lookup c ε) (oracle : StableGoal.Oracle c goal args ε)
    (reject : RejectOracle c goal args ε) (pending : Source)
    (old : Found c goal args before first src) (keep : ¬trivia c src old.rest) :
    Except ε (Option (Next c goal args before first pending src true)) := do
  if ok : first || stable src then
    return some ⟨old.shift _ (independent ok),keep,fun _ => old.probe keep (.inl rfl)⟩
  else
    let some fresh ← select lookup oracle (whenInserted true before) first src
      | return none
    match fresh.skip with
    | .isTrue _ => return none
    | .isFalse valid =>
      if same : old.chunk = fresh.chunk then
        return some ⟨fresh,valid,fun _ => old.probe keep (.inl same)⟩
      else
        let some no ← reject before (old.token pending) | return none
        return some ⟨fresh,valid,fun _ => old.probe keep (.inr no.down)⟩

def choose (lookup : Lookup c ε) (oracle : StableGoal.Oracle c goal args ε)
    (reject : RejectOracle c goal args ε) (pending : Source)
    (old : Found c goal args before first src) (keep : ¬trivia c src old.rest) (ins : Bool) :
    Except ε (Option (Next c goal args before first pending src ins)) :=
  match ins with
  | false => .ok (some ⟨old,keep,by intro eq; contradiction⟩)
  | true => rescan lookup oracle reject pending old keep

def scanFromSource (lookup : Lookup c ε)
    (oracle : StableGoal.Oracle c goal args ε) (reject : RejectOracle c goal args ε)
    (strategy : InsertionStrategy) (gate : Stream → Bool)
    (index : Nat) (before : Stream) (first : Bool)
    (pending src : Source)
    (accept : Result c goal args before first pending src → Except ε (Option α)) :
    Except ε (Option α) :=
  match src with
  | [] => ContextSearch.tryChoices (fun b => accept (.eof b)) (strategy index before none)
  | head :: tail => do
    let some old ← select lookup oracle before first (head :: tail) | return none
    match old.skip with
    | .isTrue skip =>
      scanFromSource lookup oracle reject strategy gate index before false (pending ++ old.chunk)
        old.rest (fun result => accept (.discard old.valid skip result))
    | .isFalse keep =>
      let bits := strategy index before (some (old.token pending))
      ContextSearch.tryChoices (fun ins => do
        if ins && !gate before then return none
        let some chosen ← choose lookup oracle reject pending old keep ins | return none
        let t := chosen.read.token pending
        scanFromSource lookup oracle reject strategy gate (index + 1)
          (before ++ emitTokens ins t) false [] chosen.read.rest
          (fun result => accept (.emit ins chosen.read.valid chosen.probe chosen.keep result))) bits
termination_by src.length
decreasing_by
  · exact old.progress
  · exact chosen.read.progress

end StableGoal

/-- Proof-only choice of lexical goals at stable positions. The parser
and refinement phase can eliminate the resulting existential to build
a text derivation while retaining the same tokens and insertion mask. -/
def searchContextualFast (lookup : Lookup c ε)
    (oracle : StableGoal.Oracle c goal args ε) (src : Source)
    (accept : FastContextual c goal args src → Except ε (Option α))
    (strategy : InsertionStrategy := .copyFirst) (reject : RejectOracle c goal args ε := noRejections)
    (gate : Stream → Bool := fun _ => true) :
    Except ε (Option α) :=
  StableGoal.scanFromSource lookup oracle reject strategy gate 0 []
    (goal == .Script || goal == .Module) [] src accept

def lexContextualFast (lookup : Lookup c ε) (oracle : StableGoal.Oracle c goal args ε)
    (src : Source) (decisions : List Bool) (reject : RejectOracle c goal args ε := noRejections) :
    Except ε (Option (FastContextual c goal args src)) :=
  searchContextualFast lookup oracle src (fun result => .ok (some result))
    (.decisions decisions) reject

/-- An optimized scan and a full scan with the same insertion mask must
agree on every token, including pending trivia and any virtual punctuation. -/
theorem fast_same (fast : FastContextual c goal args src) (full : Contextual c goal args src)
    (same : fast.marks = full.marks) :
    fast.original = full.original ∧ fast.tokens = full.tokens := by
  obtain ⟨other,rfl⟩ := fast.represent
  exact other.unique full same

theorem fast_spans (a : FastContextual c goal args src) :
    written a.marks a.tokens = a.original ∧ a.marks.length = a.tokens.length ∧
    ∃ trailing, rawTokens a.original ++ trailing = src := by
  obtain ⟨_,lexed⟩ := a.lexed
  exact ⟨a.restore,a.count,lexed.scan.reconstruct⟩

end Ecma262.Grammar.Chart
