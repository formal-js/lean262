module

public import Ecma262.Grammar.JSONText

@[expose] public section

namespace Ecma262.Grammar.JSONScript

open Runtime.JSON

/-- One ECMA-404 token and the corresponding ECMAScript token sequence.
A negative JSON number becomes unary minus and an unsigned NumericLiteral.
Token trivia belongs to the surrounding scan, separate from the spelling. -/
inductive Piece (c : Config) : Parser.Token → Stream → Prop where
  | null {t : Token} {source : JSString} (spell : t.text.flatMap UTF16.encode = source.val)
      (parse : Nonempty (Parse c .NullLiteral [] (input t.text))) :
      Piece c (.literal source .null) [t]
  | boolean {t : Token} {source : JSString} (spell : t.text.flatMap UTF16.encode = source.val)
      (parse : Nonempty (Parse c .BooleanLiteral [] (input t.text))) :
      Piece c (.literal source (.boolean b)) [t]
  | number {t : Token} {source : JSString} (spell : t.text.flatMap UTF16.encode = source.val)
      (parse : Nonempty (Parse c .NumericLiteral [] (input t.text))) :
      Piece c (.literal source (.number n)) [t]
  | negative {minus num : Token} {source : JSString} (sign : minus.text.map Fin.val = [45])
      (spell : 45 :: num.text.flatMap UTF16.encode = source.val) (tight : num.leading = [])
      (parse : Nonempty (Parse c .NumericLiteral [] (input num.text))) :
      Piece c (.literal source (.number n)) [minus,num]
  | string {t : Token} {source : JSString} (spell : t.text.flatMap UTF16.encode = source.val)
      (canonical : t.text = UTF16.stringToCodePoints source)
      (parse : Nonempty (Parse c .StringLiteral [] (input t.text))) :
      Piece c (.literal source (.string s)) [t]
  | leftSquare {t : Token} (spell : t.text.map Fin.val = [91]) : Piece c .leftSquare [t]
  | rightSquare {t : Token} (spell : t.text.map Fin.val = [93]) : Piece c .rightSquare [t]
  | leftBrace {t : Token} (spell : t.text.map Fin.val = [123]) : Piece c .leftBrace [t]
  | rightBrace {t : Token} (spell : t.text.map Fin.val = [125]) : Piece c .rightBrace [t]
  | colon {t : Token} (spell : t.text.map Fin.val = [58]) : Piece c .colon [t]
  | comma {t : Token} (spell : t.text.map Fin.val = [44]) : Piece c .comma [t]

inductive Correspond (c : Config) : JSONText.Tokens → Stream → Prop where
  | nil : Correspond c [] []
  | cons (piece : Piece c x chunk) (rest : Correspond c xs ts) :
      Correspond c (x :: xs) (chunk ++ ts)

theorem Correspond.head {x : Parser.Token} (h : Correspond c (x :: xs) ts) :
    ∃ chunk rest, ts = chunk ++ rest ∧ Piece c x chunk ∧ Correspond c xs rest := by
  cases h with
  | cons piece rest => exact ⟨_,_,rfl,piece,rest⟩

theorem Correspond.split {xs ys : JSONText.Tokens} (h : Correspond c (xs ++ ys) ts) :
    ∃ left right, ts = left ++ right ∧ Correspond c xs left ∧ Correspond c ys right := by
  induction xs generalizing ts with
  | nil => exact ⟨[],ts,rfl,.nil,h⟩
  | cons x xs ih =>
    obtain ⟨chunk,rest,rfl,first,tail⟩ := h.head
    obtain ⟨left,right,rfl,prefixFrom,suffixFrom⟩ := ih tail
    exact ⟨chunk ++ left,right,(List.append_assoc ..).symm,.cons first prefixFrom,suffixFrom⟩

theorem Correspond.one (h : Correspond c [x] ts) : Piece c x ts := by
  obtain ⟨_,_,rfl,first,tail⟩ := h.head
  cases tail
  simpa using first

/-- A production witness that can be embedded in every parameter
environment and before any trailing tokens. The grammar checks the same
alternative on each use. -/
structure Build (c : Config) (nt : NT) (ts : Stream) where
  rhs : List Atom
  rule : (⟨[],rhs,.always⟩ : Rule) ∈ productions c nt
  derive : ∀ (ρ : Env) (tail : Stream), Derivation c (productions c) ρ rhs (ts ++ tail) tail

namespace Build
variable {c : Config} {ts xs ys : Stream}

def call (part : Build c nt ts) {ρ : Env} {body : List Atom} {tail rest : Stream}
    {args : List Argument} (next : Derivation c (productions c) ρ body tail rest) :
    Derivation c (productions c) ρ (.call nt args :: body) (ts ++ tail) rest :=
  .call part.rule (by simp) (part.derive _ _) rfl next

def parse (b : Build c nt ts) (args : List Argument) : Parse c nt args ts :=
  List.append_nil ts ▸ (b.call (tail := []) (ρ := fun _ => false) (args := args) .done)

def chain (rule : (⟨[],[.call child args],.always⟩ : Rule) ∈ productions c nt)
    (b : Build c child ts) : Build c nt ts :=
  ⟨_,rule,fun _ _ => b.call .done⟩

def lexical {nt : NT} {inputTokens : Stream} (p : Parse c nt [] inputTokens) (ρ : Env) :
    Derivation c (productions c) ρ [.call nt []] inputTokens [] := by
  cases p with
  | call rule enabled sub check next =>
    cases next
    exact .call rule enabled sub check .done

def token (t : Token) (rule : (⟨[],[.token child []],.always⟩ : Rule) ∈ productions c nt)
    (p : Parse c child [] (input t.text)) : Build c nt [t] :=
  ⟨_,rule,fun ρ _ => .token (lexical p ρ) .done⟩

def unary (primary : Build c .PrimaryExpression ts) : Build c .UnaryExpression ts := by
  iterate 5 refine chain (.head _) ?_
  exact primary

def assignment (operand : Build c .UnaryExpression ts) : Build c .AssignmentExpression ts := by
  iterate 14 refine chain (.head _) ?_
  exact operand

def literal (base : Build c .Literal ts) : Build c .UnaryExpression ts :=
  unary (chain (.tail _ (.tail _ (.head _))) base)

def negative {minus : Token} (sign : minus.text.map Fin.val = [45])
    (operand : Build c .UnaryExpression ts) : Build c .UnaryExpression (minus :: ts) :=
  ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    fun _ _ => .word sign (operand.call .done)⟩

theorem atom (piece : Piece c (.literal s v) ts) :
    Nonempty (Build c .AssignmentExpression ts) := by
  cases piece with
  | null _ p => obtain ⟨parsed⟩ := p; exact ⟨assignment (literal (token _ (.head _) parsed))⟩
  | boolean _ p => obtain ⟨parsed⟩ := p; exact ⟨assignment (literal (token _ (.tail _ (.head _)) parsed))⟩
  | number _ p => obtain ⟨parsed⟩ := p; exact ⟨assignment (literal (token _ (.tail _ (.tail _ (.head _))) parsed))⟩
  | negative sign _ _ p =>
    obtain ⟨parsed⟩ := p
    exact ⟨assignment (negative sign (literal (token _ (.tail _ (.tail _ (.head _))) parsed)))⟩
  | string _ _ p =>
    obtain ⟨parsed⟩ := p
    exact ⟨assignment (literal (token _ (.tail _ (.tail _ (.tail _ (.head _)))) parsed))⟩

def asArray (items : Build c .ArrayLiteral ts) : Build c .AssignmentExpression ts :=
  assignment (unary (chain (.tail _ (.tail _ (.tail _ (.head _)))) items))

def asObject (items : Build c .ObjectLiteral ts) : Build c .AssignmentExpression ts :=
  assignment (unary (chain (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) items))

def emptyArray {l r : Token} (left : l.text.map Fin.val = [91]) (right : r.text.map Fin.val = [93]) :
    Build c .ArrayLiteral [l,r] :=
  ⟨_,.head _,fun _ _ => .word left (.skip (.word right .done))⟩

def array {l r : Token} (left : l.text.map Fin.val = [91]) (right : r.text.map Fin.val = [93])
    (items : Build c .ElementList ts) : Build c .ArrayLiteral (l :: ts ++ [r]) := by
  refine ⟨_,.tail _ (.head _),?_⟩
  intro ρ tail
  rw [List.cons_append,List.cons_append,List.append_assoc]
  exact .word left (items.call (.word right .done))

def first (item : Build c .AssignmentExpression ts) : Build c .ElementList ts :=
  ⟨_,.head _,fun _ _ => .skip (item.call .done)⟩

def more {t : Token} (items : Build c .ElementList xs) (comma : t.text.map Fin.val = [44])
    (item : Build c .AssignmentExpression ys) : Build c .ElementList (xs ++ t :: ys) := by
  refine ⟨_,.tail _ (.tail _ (.head _)),?_⟩
  intro ρ tail
  rw [List.append_assoc]
  exact items.call (.word comma (.skip (item.call .done)))

def emptyObject {l r : Token} (left : l.text.map Fin.val = [123]) (right : r.text.map Fin.val = [125]) :
    Build c .ObjectLiteral [l,r] :=
  ⟨_,.head _,fun _ _ => .word left (.word right .done)⟩

def object {l r : Token} (left : l.text.map Fin.val = [123]) (right : r.text.map Fin.val = [125])
    (items : Build c .PropertyDefinitionList ts) : Build c .ObjectLiteral (l :: ts ++ [r]) := by
  refine ⟨_,.tail _ (.head _),?_⟩
  intro ρ tail
  rw [List.cons_append,List.cons_append,List.append_assoc]
  exact .word left (items.call (.skip (.word right .done)))

def property {key mark : Token} (name : Parse c .StringLiteral [] (input key.text))
    (colon : mark.text.map Fin.val = [58]) (value : Build c .AssignmentExpression ts) :
    Build c .PropertyDefinition (key :: mark :: ts) := by
  let literalName : Build c .LiteralPropertyName [key] := token key (.tail _ (.head _)) name
  let propertyName : Build c .PropertyName [key] := chain (.head _) literalName
  exact ⟨_,.tail _ (.tail _ (.head _)),fun _ _ =>
    propertyName.call (.word colon (value.call .done))⟩

def firstMember (member : Build c .PropertyDefinition ts) : Build c .PropertyDefinitionList ts :=
  chain (.head _) member

def nextMember {t : Token} (members : Build c .PropertyDefinitionList xs)
    (comma : t.text.map Fin.val = [44]) (entry : Build c .PropertyDefinition ys) :
    Build c .PropertyDefinitionList (xs ++ t :: ys) := by
  refine ⟨_,.tail _ (.head _),?_⟩
  intro ρ tail
  rw [List.append_assoc]
  exact members.call (.word comma (entry.call .done))

end Build

/-- Structural induction follows ECMA-404's nonempty snoc lists. Each
member is inserted at its actual position, including duplicate keys. -/
theorem assignment (expr : JSONText.Expression xs tree) (align : Correspond c xs ts) :
    Nonempty (Build c .AssignmentExpression ts) := by
  induction expr using JSONText.Expression.rec
      (motive_2 := fun xs _ _ => ∀ ts, Correspond c xs ts → Nonempty (Build c .ElementList ts))
      (motive_3 := fun xs _ _ => ∀ ts, Correspond c xs ts → Nonempty (Build c .PropertyDefinitionList ts))
      generalizing ts with
  | literal => exact Build.atom align.one
  | emptyArray =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark
    rename_i left
    cases rest.one with
    | rightSquare right => exact ⟨Build.asArray (Build.emptyArray left right)⟩
  | emptyObject =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark
    rename_i left
    cases rest.one with
    | rightBrace right => exact ⟨Build.asObject (Build.emptyObject left right)⟩
  | array _ ih =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark
    rename_i left
    obtain ⟨_,_,rfl,inner,close⟩ := rest.split
    obtain ⟨items⟩ := ih _ inner
    cases close.one with
    | rightSquare right => exact ⟨Build.asArray (Build.array left right items)⟩
  | object _ ih =>
    obtain ⟨_,_,rfl,mark,rest⟩ := align.head
    cases mark
    rename_i left
    obtain ⟨_,_,rfl,inner,close⟩ := rest.split
    obtain ⟨items⟩ := ih _ inner
    cases close.one with
    | rightBrace right => exact ⟨Build.asObject (Build.object left right items)⟩
  | first _ ih =>
    rename_i ts h
    obtain ⟨value⟩ := ih h
    exact ⟨Build.first value⟩
  | more _ _ prior last =>
    rename_i ts h
    obtain ⟨_,_,rfl,before,rest⟩ := h.split
    obtain ⟨_,_,rfl,mark,after⟩ := rest.head
    cases mark
    rename_i comma
    obtain ⟨items⟩ := prior _ before
    obtain ⟨value⟩ := last after
    exact ⟨Build.more items comma value⟩
  | firstMember _ ih =>
    rename_i ts h
    obtain ⟨_,_,rfl,key,rest⟩ := h.head
    cases key
    rename_i parsed _ _
    obtain ⟨name⟩ := parsed
    obtain ⟨_,_,rfl,mark,after⟩ := rest.head
    cases mark
    rename_i colon
    obtain ⟨value⟩ := ih after
    exact ⟨Build.firstMember (Build.property name colon value)⟩
  | nextMember _ _ prior last =>
    rename_i ts h
    obtain ⟨_,_,rfl,before,rest⟩ := h.split
    obtain ⟨_,_,rfl,mark,next⟩ := rest.head
    cases mark
    rename_i comma
    obtain ⟨_,_,rfl,key,more⟩ := next.head
    cases key
    rename_i parsed _ _
    obtain ⟨name⟩ := parsed
    obtain ⟨_,_,rfl,mark,after⟩ := more.head
    cases mark
    rename_i colon
    obtain ⟨items⟩ := prior _ before
    obtain ⟨value⟩ := last after
    exact ⟨Build.nextMember items comma (Build.property name colon value)⟩

namespace Build
variable {c : Config} {ts : Stream} {lp rp semi : Token}

def expression (part : Build c .AssignmentExpression ts) : Build c .Expression ts :=
  chain (.head _) part

def cover (inner : Build c .Expression ts)
    (left : lp.text.map Fin.val = [40]) (right : rp.text.map Fin.val = [41]) :
    Build c .CoverParenthesizedExpressionAndArrowParameterList (lp :: (ts ++ [rp])) := by
  refine ⟨_,.tail _ (.head _),?_⟩
  intro ρ tail
  rw [List.cons_append,List.append_assoc]
  exact .word left (inner.call (.skip (.word right .done)))

def parenthesized (inner : Build c .Expression ts)
    (left : lp.text.map Fin.val = [40]) (right : rp.text.map Fin.val = [41]) :
    Build c .ParenthesizedExpression (lp :: (ts ++ [rp])) := by
  refine ⟨_,.head _,?_⟩
  intro ρ tail
  rw [List.cons_append,List.append_assoc]
  exact .word left (inner.call (.word right .done))

def grouping (part : Build c .CoverParenthesizedExpressionAndArrowParameterList ts) :
    Build c .PrimaryExpression ts := by
  refine chain (args := [.pass .Yield, .pass .Await]) ?_ part
  iterate 12 apply List.Mem.tail
  exact .head _

def statement (expr : Build c .Expression (lp :: ts))
    (left : lp.text.map Fin.val = [40]) (last : semi.text.map Fin.val = [59]) :
    Build c .ExpressionStatement (lp :: (ts ++ [semi])) := by
  refine ⟨_,.head _,?_⟩
  intro ρ tail
  rw [List.cons_append,List.append_assoc]
  refine .look ?_ (expr.call (.word last .done))
  simp [ahead,left]

def script (stmt : Build c .ExpressionStatement ts) : Build c .Script ts := by
  let s : Build c .Statement ts := chain (.tail _ (.tail _ (.tail _ (.head _)))) stmt
  let item : Build c .StatementListItem ts := chain (.head _) s
  let items : Build c .StatementList ts := chain (.head _) item
  let body : Build c .ScriptBody ts := chain (.head _) items
  exact ⟨_,.head _,fun _ _ => .take (body.call .done)⟩

def wrap (inner : Build c .Expression ts) (left : lp.text.map Fin.val = [40])
    (right : rp.text.map Fin.val = [41]) (last : semi.text.map Fin.val = [59]) :
    Build c .Script (lp :: (ts ++ [rp,semi])) := by
  have expr := expression (assignment (unary (grouping (cover inner left right))))
  have full := script (statement expr left last)
  rw [List.append_assoc] at full
  exact full

end Build

variable {c : Config} {xs : JSONText.Tokens} {ts : Stream} {tree : Tree} {lp rp semi : Token}

/-- ParseJSON's wrapper, with the enclosing expression statement's
negative lookahead discharged by the opening parenthesis. -/
theorem wrapped (expr : JSONText.Expression xs tree) (align : Correspond c xs ts)
    (left : lp.text.map Fin.val = [40]) (right : rp.text.map Fin.val = [41])
    (last : semi.text.map Fin.val = [59]) :
    Nonempty (Parse c .Script [] (lp :: (ts ++ [rp,semi]))) := by
  obtain ⟨value⟩ := assignment expr align
  exact ⟨((value.expression).wrap left right last).parse []⟩

/-- The same body and token span also parse under the required
supplemental grammar, without a trailing comma or parameter rest. -/
theorem supplemental (expr : JSONText.Expression xs tree) (align : Correspond c xs ts)
    (left : lp.text.map Fin.val = [40]) (right : rp.text.map Fin.val = [41]) (env : Env) :
    Nonempty (Parse c .ParenthesizedExpression (arrowArgs env) (lp :: (ts ++ [rp]))) := by
  obtain ⟨value⟩ := assignment expr align
  exact ⟨(value.expression.parenthesized left right).parse _⟩

end Ecma262.Grammar.JSONScript
