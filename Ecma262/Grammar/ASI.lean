module

public import Ecma262.Grammar.ASI.Pairs
public import Ecma262.Grammar.Refinement

@[expose] public section

namespace Ecma262.Grammar.ASI

def semi : Token := ⟨[59],false,[]⟩

def afterRightParen (before : Stream) : Bool :=
  before.getLast?.any fun t => t.text == [41]

/-- Parsing proceeds left to right. When inserting a semicolon could
change a lookahead already examined at the preceding token, a permitted
semicolon must be reachable with that lookahead held fixed. Earlier
siblings inspect at most this one token beyond their own span. -/
def preserves (c : Config) (goal : NT) (args : List Argument) (before : Stream)
    (t : Token) : Prop :=
  LexicalDeterminism.across before t = true →
    ∃ role, atObserved c goal args before semi [] t role false none ∧
      insertSemicolon role (.restricted true) = true

/-- Branches one and three apply before an actual, already recognized token.
The final derivation fixes which role the inserted token really has. -/
inductive BeforeToken (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (t : Token) (rest : Stream) (role : SemicolonRole) : Prop
  | offending (bad : ¬ allowed c goal args before t rest)
      (site : insertSemicolon role (.offending t.lineBefore (t.text == [125])
        (afterRightParen before)) = true)
      (kept : preserves c goal args before t)
  | restricted (possible : restrictedToken c goal args before t rest)
      (site : insertSemicolon role (.restricted t.lineBefore) = true)

/-- A complete parse rules out an offending token at any copied position.
For a restricted token we must also rule out a competing mandatory
insertion, subject to the empty-statement and for-header overrides. -/
def mandatory (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (t : Token) (rest : Stream) : Prop :=
  t.lineBefore = true ∧ restrictedToken c goal args before t rest ∧
  ∃ role, atToken c goal args before semi (t :: rest) role false none ∧
    insertSemicolon role (.restricted true) = true

/-- Input and output are separate streams. The Boolean list distinguishes
an inserted semicolon from an explicitly written one with the same spelling.
Each step either consumes a real token or is the end of input. -/
inductive Steps (c : Config) (goal : NT) (args : List Argument) :
    Stream → Stream → Stream → List Bool → List SemicolonRole → Prop
  | finish : Steps c goal args before [] [] [] []
  | eof (incomplete : ¬ Nonempty (Parse c goal args before))
      (permitted : insertSemicolon role (.endOfInput true) = true) :
      Steps c goal args before [] [semi] [true] [role]
  | copy (keep : ¬ mandatory c goal args before t rest)
      (next : Steps c goal args (before ++ [t]) rest output marks rs) :
      Steps c goal args before (t :: rest) (t :: output) (false :: marks) (role :: rs)
  | insert (site : BeforeToken c goal args before t rest role)
      (next : Steps c goal args (before ++ [semi,t]) rest output marks rs) :
      Steps c goal args before (t :: rest) (semi :: t :: output)
        (true :: false :: marks) (role :: actual :: rs)

def written : List Bool → Stream → Stream
  | [], ts => ts
  | _, [] => []
  | false :: marks,t :: ts => t :: written marks ts
  | true :: marks,_ :: ts => written marks ts

theorem Steps.restore (steps : Steps c goal args before src out marks rs) :
    written marks out = src := by
  induction steps <;> simp_all [written]

theorem Steps.count (steps : Steps c goal args before src out marks rs) :
    marks.length = out.length ∧ rs.length = out.length := by
  induction steps <;> simp_all

theorem BeforeToken.permitted (h : BeforeToken c goal args before t rest role) :
    role ≠ .emptyStatement ∧ role ≠ .forSeparator := by
  cases role <;> cases h <;> simp_all [insertSemicolon]

theorem Steps.protected {i : Nat} (steps : Steps c goal args before src out marks rs)
    (hit : marks[i]? = some true) :
    rs[i]? ≠ some .emptyStatement ∧ rs[i]? ≠ some .forSeparator := by
  induction steps generalizing i with
  | finish => simp at hit
  | eof _ permitted =>
    cases i with
    | zero =>
      simp only [insertSemicolon,Bool.and_eq_true,bne_iff_ne] at permitted
      simp_all
    | succ i => simp at hit
  | copy _ _ ih =>
    cases i with
    | zero => simp at hit
    | succ i => exact ih hit
  | insert site _ ih =>
    cases i with
    | zero => simpa using site.permitted
    | succ i =>
      cases i with
      | zero => simp at hit
      | succ i => exact ih hit

/-- Every actual insertion sequence is also in the larger relation that
allows arbitrary semicolons at boundaries. This gives a bridge to the
negative syntax criterion without presupposing its implementation. -/
theorem Steps.weaken (steps : Steps c goal args before src out marks rs)
    {P : Stream → Stream → Prop}
    (nil : P [] []) (next : ∀ {t xs ys}, P xs ys → P (t :: xs) (t :: ys))
    (insert : ∀ {xs ys}, P xs ys → P xs (semi :: ys)) : P src out := by
  induction steps with
  | finish => exact nil
  | eof _ _ => exact insert nil
  | copy _ _ ih => exact next ih
  | insert _ _ ih => exact insert (next ih)

def emitTokens (inserted : Bool) (t : Token) : Stream :=
  if inserted then [semi,t] else [t]

def emitMask (inserted : Bool) : List Bool :=
  if inserted then [true,false] else [false]

/-- When a semicolon changes the lexical goal, distinguish the original
lookahead at this source position from the token eventually consumed.
An alternative lexeme cannot make a permitted division into an offending
regexp. No syntactic lookahead in the draft tests tokens beyond a slash,
division-assignment, right brace, regexp, TemplateMiddle, or TemplateTail,
so rejection of a changed lexeme is independent of its continuation. -/
def lookaheadAtInsertion (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) (pending source chunk : Source) : Prop :=
  ∃ r template old rest,
    lexicalContext c goal args before first r template ∧
    Longest c (chooseGoal first r template) source old rest ∧
    ¬ trivia c source rest ∧
    (old = chunk ∨ ∀ suffix,
      ¬ allowed c goal args before ⟨old,containsLT pending,pending⟩ suffix)

theorem lookaheadAtInsertion.fixed
    (ctx : lexicalContext c goal args before first r template)
    (scanned : Longest c (chooseGoal first r template) source old rest)
    (ok : allowed c goal args before ⟨old,containsLT pending,pending⟩ suffix)
    (probe : lookaheadAtInsertion c goal args before first pending source chunk) :
    old = chunk := by
  obtain ⟨_,_,_,_,ctx',scanned',_,status⟩ := probe
  rw [lexicalContext.unique ctx' ctx] at scanned'
  obtain ⟨rfl,rfl⟩ := scanned.unique scanned'
  exact status.resolve_right (fun h => h suffix ok)

def whenInserted (inserted : Bool) (before : Stream) : Stream :=
  if inserted then before ++ [semi] else before

/-- Lexical input elements use the goal at the position in the final
parse. At insertions the original lookahead must also be justified
against the goal before the semicolon. Whitespace and comments are
read before the decision and their line terminators are preserved. -/
inductive Lexed (c : Config) (goal : NT) (args : List Argument) :
    Stream → Bool → Source → List (Bool × Bool) → Source → Stream → List Bool → Prop
  | eof (optional : marks = [] ∨ marks = [true]) :
      Lexed c goal args before first pending [] [] [] marks
  | discard (ctx : lexicalContext c goal args before first r tail)
      (step : Longest c (chooseGoal first r tail) source chunk rest)
      (skip : trivia c source rest)
      (next : Lexed c goal args before false (pending ++ chunk) gs rest tokens marks) :
      Lexed c goal args before first pending ((r,tail) :: gs) source tokens marks
  | emit (ctx : lexicalContext c goal args (whenInserted inserted before) first r tail)
      (probe : inserted = true → lookaheadAtInsertion c goal args before first pending source chunk)
      (step : Longest c (chooseGoal first r tail) source chunk rest)
      (keep : ¬trivia c source rest)
      (next : Lexed c goal args
         (before ++ emitTokens inserted ⟨chunk,containsLT pending,pending⟩)
         false [] gs rest tokens marks) :
      Lexed c goal args before first pending ((r,tail) :: gs) source
        (⟨chunk,containsLT pending,pending⟩ :: tokens) (emitMask inserted ++ marks)

theorem Lexed.scan (lex : Lexed c goal args before first pending gs source tokens marks) :
    Scan c first pending gs source tokens := by
  induction lex with
  | eof => exact .endOfInput
  | discard _ step skip _ ih => exact .discard step skip ih
  | emit _ _ step keep _ ih => exact .emit step keep ih

/-- Syntactic parent spans omit virtual tokens so a function's original
source text does not acquire punctuation. Terminal nodes retain the parsed
punctuator for syntax-directed evaluation. Lexical children use character
positions and must not be filtered by the syntactic token mask. -/
def restoreSpans (marks : List Bool) (tree : Node) : Node :=
  (tree.fold (α := List Bool → Node) fun node below mask =>
    match node with
    | .production nt span env children =>
      let (_,rev) := (children.zip below).foldl (fun (rest,acc) (child,f) =>
        (rest.drop child.span.length, f rest :: acc)) (mask,[])
      .production nt (written mask span) env rev.reverse
    | _ => node) marks

theorem restored_root (parse : Parse c goal args out)
    (steps : Steps c goal args [] src out marks (roles .other parse))
    (refined : Refines c (root parse) tree) :
    (restoreSpans marks tree).span = src := by
  have span : tree.span = out := by rw [← refined.span]; cases parse with
    | call _ _ _ _ next => cases next; rfl
  have sym : tree.symbol = some goal := by rw [← refined.symbol]; cases parse with
    | call _ _ _ _ next => cases next; rfl
  cases tree with
  | terminal => contradiction
  | token =>
    have h : ∀ {x y}, Refines c x y → (∀ n t env ns, x = .production n t env ns →
        ∃ n' t' env' ns', y = .production n' t' env' ns') := by
      intro x y h
      cases h <;> intros <;> first | subst_vars; exact ⟨_,_,_,_,rfl⟩ | contradiction
    cases parse with
    | call _ _ _ _ next =>
      cases next
      obtain ⟨_,_,_,_,eq⟩ := h refined _ _ _ _ rfl
      contradiction
  | production nt ts env children =>
    change written marks ts = src
    change ts = out at span
    rw [span]
    exact steps.restore

/-- Successful source-level derivation. Refinement consumes the same
augmented spans as the underlying parse, then the virtual punctuation is
removed from the source spans supplied to evaluation. -/
inductive Text (c : Config) (goal : NT) (args : List Argument) (source : Source) : Node → Prop
  | parsed (lex : Lexed c goal args [] (goal == .Script || goal == .Module) [] gs source original marks)
      (parse : Parse c goal args tokens)
      (steps : Steps c goal args [] original tokens marks (roles .other parse))
      (refined : Refines c (root parse) tree) :
      Text c goal args source (restoreSpans marks tree)

theorem Text.reconstruct (h : Text c goal args source tree) :
    ∃ trailing, rawTokens tree.span ++ trailing = source := by
  cases h with
  | parsed lex parse steps refined =>
    rw [restored_root parse steps refined]
    simpa using lex.scan.reconstruct

/-- Source-level parsing with every supplemental grammar obligation
discharged *before* stripping virtual punctuation from source spans.
The augmented terminal children remain available to the SDOs. -/
inductive RefinedText (c : Config) (goal : NT) (args : List Argument)
    (source : Source) : Node → Prop where
  | parsed (lex : Lexed c goal args [] (goal == .Script || goal == .Module) [] gs source original marks)
      (parse : Parse c goal args tokens)
      (steps : Steps c goal args [] original tokens marks (roles .other parse))
      (refined : FullyRefines c (root parse) tree) :
      RefinedText c goal args source (restoreSpans marks tree)

theorem RefinedText.text (h : RefinedText c goal args source tree) :
    Text c goal args source tree := by
  cases h with
  | parsed lex parse steps refined => exact .parsed lex parse steps refined.refines

theorem RefinedText.reconstruct (h : RefinedText c goal args source tree) :
    ∃ trailing, rawTokens tree.span ++ trailing = source := h.text.reconstruct

/-- A failed supplemental parse is an early error of the original
derivation. The failed request still sees inserted semicolons. -/
inductive SupplementalError (c : Config) (goal : NT) (args : List Argument)
    (source : Source) : Prop where
  | parsed (lex : Lexed c goal args [] (goal == .Script || goal == .Module) [] gs source original marks)
      (parse : Parse c goal args tokens)
      (steps : Steps c goal args [] original tokens marks (roles .other parse))
      (failed : Supplemental.Failure c (root parse)) :
      SupplementalError c goal args source

theorem refines_restoreSpans_symbol {c : Config} {x y : Node} (step : Refines c x y)
    (mask : List Bool) : (restoreSpans mask y).symbol = x.symbol := by
  rw [step.symbol]
  cases y <;> rfl

theorem restoreSpans_symbol (mask : List Bool) (x : Node) :
    (restoreSpans mask x).symbol = x.symbol := by cases x <;> rfl

end Ecma262.Grammar.ASI
