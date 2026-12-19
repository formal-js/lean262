module

public import Ecma262.Grammar.Productions

@[expose] public section

namespace Ecma262.Grammar
abbrev Source := List CodePoint

inductive Goal where
  | initial | div | regexp | regexpOrTail | divOrTail
  deriving DecidableEq
def Goal.nt : Goal → NT
  | .initial => .InputElementHashbangOrRegExp
  | .div => .InputElementDiv
  | .regexp => .InputElementRegExp
  | .regexpOrTail => .InputElementRegExpOrTemplateTail
  | .divOrTail => .InputElementTemplateTail

def chooseGoal (first regexp tail : Bool) : Goal :=
  if first then .initial
  else if regexp then (if tail then .regexpOrTail else .regexp)
  else if tail then .divOrTail else .div

def lexical (c : Config) (nt : NT) (src rest : Source) : Prop :=
  Derives c (fun _ => false) [.call nt []] (input src) (input rest)

structure Longest (c : Config) (g : Goal) (src chunk rest : Source) : Prop where
  parts : src = chunk ++ rest
  nonempty : chunk ≠ []
  recognized : lexical c g.nt src rest
  maximal : ∀ other, lexical c g.nt src other → rest.length ≤ other.length
  afterNumber : lexical c .NumericLiteral src rest →
    ∀ endPos, ¬lexical c .IdentifierStart rest endPos ∧ ¬lexical c .DecimalDigit rest endPos

theorem Longest.unique (a : Longest c g src xs ys) (b : Longest c g src us vs) :
    xs = us ∧ ys = vs := by
  have k := Nat.le_antisymm (a.maximal _ b.recognized) (b.maximal _ a.recognized)
  have eq := a.parts.symm.trans b.parts
  have l := congrArg List.length eq
  simp only [List.length_append, k] at l
  have len : xs.length = us.length := by omega
  have u := congrArg (List.take xs.length) eq
  rw [List.take_left, len, List.take_left] at u
  subst us
  exact ⟨rfl, List.append_cancel_left eq⟩

def trivia (c : Config) (src rest : Source) : Prop :=
  lexical c .WhiteSpace src rest ∨ lexical c .LineTerminator src rest ∨
  lexical c .Comment src rest ∨ lexical c .HashbangComment src rest ∨
  lexical c .HTMLCloseComment src rest

def containsLT (s : Source) := s.any (fun p => [10,13,8232,8233].contains p.val)

/-- The syntactic context supplies the pair (regexp permitted, template
tail permitted) at each step. Intervening trivia is retained on the next token so
function source text includes comments and white space. Only the first input element allows a hashbang. -/
inductive Scan (c : Config) : Bool → Source → List (Bool × Bool) → Source → Stream → Prop where
  | endOfInput : Scan c first pending [] [] []
  | discard (step : Longest c (chooseGoal first r t) src chunk rest)
      (skip : trivia c src rest)
      (next : Scan c false (pending ++ chunk) gs rest tokens) :
      Scan c first pending ((r,t) :: gs) src tokens
  | emit (step : Longest c (chooseGoal first r t) src chunk rest)
      (keep : ¬trivia c src rest)
      (next : Scan c false [] gs rest tokens) :
      Scan c first pending ((r,t) :: gs) src (⟨chunk,containsLT pending,pending⟩ :: tokens)

def tokenizes (c : Config) (contexts : List (Bool × Bool)) (src : Source) (tokens : Stream) :=
  Scan c true [] contexts src tokens

theorem Scan.deterministic (a : Scan c f l gs src xs) (b : Scan c f l gs src ys) :
    xs = ys := by
  induction a generalizing ys with
  | endOfInput => cases b; rfl
  | discard step skip next ih =>
    cases b with
    | discard other _ tail =>
      obtain ⟨rfl,rfl⟩ := step.unique other
      exact ih tail
    | emit other keep _ =>
      obtain ⟨rfl,rfl⟩ := step.unique other
      exact False.elim (keep skip)
  | emit step keep next ih =>
    cases b with
    | discard other skip _ =>
      obtain ⟨rfl,rfl⟩ := step.unique other
      exact False.elim (keep skip)
    | emit other _ tail =>
      obtain ⟨rfl,rfl⟩ := step.unique other
      rw [ih tail]

def rawTokens (ts : Stream) : Source := ts.flatMap (fun t => t.leading ++ t.text)

def sourceText : Stream → Source
  | [] => []
  | t :: ts => t.text ++ rawTokens ts

theorem Scan.reconstruct (scan : Scan c first pending goals src ts) :
    ∃ trailing, rawTokens ts ++ trailing = pending ++ src := by
  induction scan with
  | endOfInput => exact ⟨_,rfl⟩
  | discard step _ _ ih =>
    obtain ⟨trail,h⟩ := ih
    exact ⟨trail,by rw [h, step.parts, List.append_assoc]⟩
  | emit step _ _ ih =>
    obtain ⟨trail,h⟩ := ih
    refine ⟨trail,?_⟩
    simp only [List.nil_append] at h
    simp [rawTokens] at h ⊢
    rw [h,step.parts]

inductive SemicolonRole where
  | emptyStatement | forSeparator | doWhileEnd | other
  deriving DecidableEq
inductive InsertionSite where
  | offending (lineBefore closeBrace afterRightParen : Bool)
  | endOfInput (incomplete : Bool)
  | restricted (lineBefore : Bool)

/-- Conditional on the parser identifying the insertion site and the
syntactic role the new semicolon would play. -/
def insertSemicolon (role : SemicolonRole) (site : InsertionSite) : Bool :=
  role != .emptyStatement && role != .forSeparator &&
    match site with
    | .offending line brace paren => line || brace || (paren && role == .doWhileEnd)
    | .endOfInput incomplete => incomplete
    | .restricted line => line

theorem no_for_separator (site : InsertionSite) :
    insertSemicolon .forSeparator site = false := rfl
theorem input_injective {a b : Source} (h : input a = input b) : a = b := by
  simpa [input,List.flatMap_map] using congrArg (List.flatMap Token.text) h

theorem spelling_of_input (ps : Source) : spelling (input ps) = ps.map Fin.val := by
  induction ps <;> simp_all [spelling,input]

theorem source_eq_slash (ps : Source) (sp : ps.map Fin.val = [47]) : ps = [47] := by
  obtain ⟨x,rfl,h⟩ := List.map_eq_singleton_iff.mp sp
  rw [show x = 47 from Fin.ext h]

theorem sourceText_input (ps : Source) : sourceText (input ps) = ps := by
  have raw (xs : Source) : rawTokens (input xs) = xs := by
    induction xs <;> simp_all [rawTokens,input,List.flatMap_map]
  cases ps with
  | nil => rfl
  | cons p ps =>
    change [p] ++ rawTokens (input ps) = _
    rw [raw];rfl

end Ecma262.Grammar
