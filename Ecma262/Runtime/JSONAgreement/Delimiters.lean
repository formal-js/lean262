module

public import Ecma262.Runtime.SourceAgreement.Localization.Projection
public import Ecma262.Grammar.Chart.LexicalTotal.Rank
public import Ecma262.Grammar.JSONScript.Refined

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAgreement
open Grammar SourceAgreement.Localization Parens
open Chart.LexicalTotal.Rank (nullable allowed emptyAtom bounds zero)

set_option maxRecDepth 8192

/-- No token strictly inside the pair is itself a parenthesis.
Parentheses within quoted strings have no bearing on this test. -/
def Interior (ts : Stream) :=
  ∀ t ∈ ts, t.text.map Fin.val ≠ [40] ∧ t.text.map Fin.val ≠ [41]

variable {ts us vs rest : Stream} {lp rp : Token}

private theorem interior_walk (clean : Interior ts) (n : Nat) : walk n ts = some n := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨left,right⟩ := clean t (.head _)
    simp only [walk,bump,ite_eq_right left,ite_eq_right right,Option.bind_some]
    exact ih fun _ m => clean _ (.tail _ m)

structure Pair (ts : Stream) : Prop where
  wrapped : ∃ l inside r, ts = l :: (inside ++ [r]) ∧ l.text = [40] ∧
      r.text.map Fin.val = [41] ∧ Interior inside

theorem Pair.starts (h : Pair ts) : ∃ t tail, ts = t :: tail ∧ t.text = [40] := by
  obtain ⟨l,_,_,rfl,left,_⟩ := h.wrapped
  exact ⟨_,_,rfl,left⟩

/-- A nonempty syntactic constituent at the opening delimiter must
extend at least through the matching closing delimiter. -/
theorem Pair.whole (h : Pair ts) (eq : ts = us ++ vs)
    (ne : us ≠ []) (balance : walk 0 us = some 0) : vs = [] := by
  obtain ⟨l,inside,r,rfl,left,_,clean⟩ := h.wrapped
  cases us with
  | nil => contradiction
  | cons t us =>
    obtain ⟨rfl,restEq⟩ := List.cons.inj eq
    cases vs with
    | nil => rfl
    | cons v vs =>
      rcases List.append_eq_append_iff.mp restEq with ⟨extra,e,k⟩ | ⟨extra,e,k⟩
      · have len := congrArg List.length k
        simp at len
        have same : extra = [] := by apply List.length_eq_zero_iff.mp; omega
        subst extra
        have same' : us = inside := by simpa using e
        subst us
        rw [walk,left,List.append_nil] at balance
        exact False.elim (by
          have bad : walk 1 inside = some 0 := balance
          rw [interior_walk clean] at bad
          contradiction)
      · have prefixClean : Interior us := fun x m =>
          clean _ (by rw [e]; exact List.mem_append_left _ m)
        rw [walk,left] at balance
        have bad : walk 1 us = some 0 := balance
        rw [interior_walk prefixClean] at bad
        contradiction

theorem nonempty {r : Rule} (row : r ∈ productions c nt) (notNull : nullable nt = false)
    (d : Derivation c (productions c) env r.rhs (ts ++ rest) rest) : ts ≠ [] := by
  intro eq
  obtain ⟨safe,necessary,_⟩ := bounds (lex := false) rfl row
  subst ts
  have bad := necessary (zero d safe rfl)
  rw [notNull] at bad
  contradiction

def excluded : List NT :=
  [.BlockStatement,.Block,.VariableStatement,.EmptyStatement,.IfStatement,.BreakableStatement,
   .ContinueStatement,.BreakStatement,.ReturnStatement,.WithStatement,.LabelledStatement,
   .ThrowStatement,.TryStatement,.DebuggerStatement,.Declaration,.IterationStatement,
   .DoWhileStatement,.WhileStatement,.ForStatement,.ForInOfStatement,.SwitchStatement,
   .LabelIdentifier,.Identifier,.IdentifierName,.IdentifierStart,.IdentifierStartChar,
   .UnicodeIDStart,.HoistableDeclaration,.FunctionDeclaration,.GeneratorDeclaration,
   .AsyncFunctionDeclaration,.AsyncGeneratorDeclaration,.ClassDeclaration,.LexicalDeclaration,
   .LetOrConst,.UsingDeclaration,.AwaitUsingDeclaration,.CoverAwaitExpressionAndAwaitUsingDeclarationHead,
   .IdentifierReference,.Literal,.NullLiteral,.BooleanLiteral,.NumericLiteral,.StringLiteral,
   .DecimalLiteral,.DecimalBigIntegerLiteral,.DecimalIntegerLiteral,.DecimalDigit,.NonZeroDigit,.LegacyOctalIntegerLiteral,.NonOctalDecimalIntegerLiteral,
   .NonDecimalIntegerLiteral,.BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral,
   .ArrayLiteral,.ObjectLiteral,.FunctionExpression,.ClassExpression,.GeneratorExpression,
   .AsyncFunctionExpression,.AsyncGeneratorExpression,.RegularExpressionLiteral,.TemplateLiteral,
   .NoSubstitutionTemplate,.SubstitutionTemplate,.TemplateHead,.PrivateIdentifier,.SuperProperty,
   .MetaProperty,.NewTarget,.ImportMeta,.SuperCall,.ImportCall,.YieldExpression]

private theorem closed : ParseFailure.Closed {} excluded 40 := by rfl

theorem no_start (d : Derivation {} (productions {}) env body src final)
    (forbidden : ParseFailure.excludesFirst excluded 40 body)
    (starts : ∃ t tail, src = t :: tail ∧ t.text = [40]) : False := by
  obtain ⟨t,tail,eq,head⟩ := starts
  exact ParseFailure.Closed.noStart closed d forbidden eq head

/-- None of these single nonterminal alternatives can occupy exactly
the pair. For instance a call needs a callee *and* another argument list. -/
def other : List NT :=
  [.CallExpression,.CoverCallExpressionAndAsyncArrowHead,.OptionalExpression,
   .ArrowFunction,.AsyncArrowFunction,.CoalesceExpression,
   .StatementList,.StatementListItem,.Statement,.ExpressionStatement]

def reject : List Atom → Bool
  | .look _ _ :: tail => reject tail
  | .call nt args :: tail =>
    ParseFailure.excludesFirst excluded 40 [.call nt args] ||
    if tail.isEmpty then other.contains nt
    else LexicalAudit.syntactic nt && !nullable nt && tail.all (allowed false) &&
      !tail.all emptyAtom
  | .word txt :: _ => txt != [40]
  | .token nt _ :: _ => excluded.contains nt
  | _ => false

private theorem other_rules :
    other.all (fun n => (productions {} n).all (fun r => reject r.rhs)) := by rfl

theorem rejected (d : Derivation {} (productions {}) env body src final)
    (bad : reject body) (pair : Pair ts) (eq : src = ts ++ final) : False := by
  induction d with
  | look _ _ ih => exact ih bad eq
  | @call nt r env args part mid tail rest row _ sub _ next ih _ =>
    rw [reject] at bad
    rcases Bool.or_eq_true_iff.mp bad with first|clash
    · obtain ⟨t,tail,rfl,left⟩ := pair.starts
      exact ParseFailure.Closed.noStart closed sub
        (List.all_eq_true.mp (List.all_eq_true.mp closed _ (List.contains_iff_mem.mp first))
          _ row) (t := t) (tail := tail ++ rest) eq left
    cases tail with
    | nil =>
      cases next
      exact ih (List.all_eq_true.mp (List.all_eq_true.mp other_rules _
        (List.contains_iff_mem.mp clash)) _ row) eq
    | cons a tail =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,Bool.and_eq_true,
        Bool.not_eq_true'] at clash
      obtain ⟨⟨⟨syn,positive⟩,safe⟩,must⟩ := clash
      obtain ⟨extra,ext⟩ := next.suffix
      have full : ts = part ++ extra := by
        apply List.append_cancel_right (bs := rest)
        rw [List.append_assoc,←ext,eq]
      have empty := pair.whole full (nonempty row positive sub)
        (balanced_rule syn row sub 0)
      rw [empty,List.nil_append] at ext
      have impossible := zero next safe (by rw [ext])
      rw [must] at impossible
      contradiction
  | word h _ _ =>
    obtain ⟨t,tail,rfl,left⟩ := pair.starts
    cases eq
    rw [reject,←h,left] at bad
    contradiction
  | token sub _ _ _ =>
    obtain ⟨t,tail,rfl,left⟩ := pair.starts
    cases eq
    rw [left] at sub
    exact ParseFailure.Closed.noStart closed sub bad (t := ⟨[40],false,[]⟩)
      (tail := []) (suffix := []) rfl rfl
  | _ => contradiction


theorem excluded_pair (licensed : Licensed {} nt env ts rest xs)
    (no : other.contains nt) (pair : Pair ts) : False := by
  obtain ⟨r,row,_,_,d,_⟩ := licensed
  exact rejected d (List.all_eq_true.mp (List.all_eq_true.mp other_rules _
    (List.contains_iff_mem.mp no)) _ row) pair rfl

theorem noSplit (pair : Pair ts) (member : r ∈ productions {} nt)
    (syn : LexicalAudit.syntactic nt) (positive : nullable nt = false)
    (sub : Derivation {} (productions {}) env r.rhs (part ++ mid) mid)
    (eq : part ++ mid = ts ++ rest) (contained : ∃ tail, mid = tail ++ rest) :
    part = ts ∧ mid = rest := by
  obtain ⟨tail,rfl⟩ := contained
  rw [←List.append_assoc] at eq
  have same := List.append_cancel_right eq
  have empty := pair.whole same.symm (nonempty member positive sub)
    (balanced_rule syn member sub 0)
  subst tail
  exact ⟨by simpa using same, rfl⟩

end Ecma262.Runtime.JSONAgreement
