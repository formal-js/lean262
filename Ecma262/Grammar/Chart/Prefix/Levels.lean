module

public import Ecma262.Grammar.LexicalAudit
public import Ecma262.Grammar.ParseFailure.First
public import Ecma262.Grammar.Notation.Terminals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix.Levels
open LexicalAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- Count literal brace pairs for the await cover. Independently
count unclosed template substitutions and balance parentheses when
choosing the lexical goal. -/
inductive Kind where | brace | template | paren

/-- Required initial depth and net change. A semicolon outside
literal braces is forbidden in an await cover. Template continuations
require an open substitution, even when their net change is zero. -/
abbrev Effect := Int × Int

def physical : Kind → List Nat → Effect
  | .paren, [40] => (0,1)
  | .paren, [41] => (1,-1)
  | .brace, [123] => (0,1)
  | .brace, [125] => (1,-1)
  | .brace, [59] => (1,0)
  | .template, 96 :: body => if body.getLast? = some 123 then (0,1) else (0,0)
  | .template, 125 :: x :: xs => if (x::xs).getLast? = some 123 then (1,0) else (1,-1)
  | _,_ => (0,0)

def lexical : Kind → NT → Effect
  | .template,.TemplateHead => (0,1)
  | .template,.TemplateMiddle => (1,0)
  | .template,.TemplateTail => (1,-1)
  | _,_ => (0,0)

/-- These declarations and statements can contain an exposed
semicolon. Their uses inside an expression must be enclosed in braces. -/
private def statements : NT → Bool
  | .Statement | .Declaration | .BreakableStatement
  | .StatementList | .StatementListItem | .LexicalDeclaration
  | .UsingDeclaration | .AwaitUsingDeclaration | .VariableStatement
  | .EmptyStatement | .ExpressionStatement | .IfStatement
  | .IterationStatement | .DoWhileStatement | .WhileStatement
  | .ForStatement | .ForInOfStatement | .ContinueStatement
  | .BreakStatement | .ReturnStatement | .WithStatement
  | .CaseClauses | .CaseClause | .DefaultClause
  | .LabelledStatement | .LabelledItem | .ThrowStatement
  | .DebuggerStatement | .FunctionBody | .FunctionStatementList
  | .GeneratorBody | .AsyncGeneratorBody | .ClassBody
  | .ClassElementList | .ClassElement | .ClassStaticBlockBody
  | .ClassStaticBlockStatementList | .AsyncFunctionBody | .Script
  | .ScriptBody | .Module | .ModuleBody
  | .ModuleItemList | .ModuleItem | .ImportDeclaration
  | .ExportDeclaration => true
  | _ => false

def entry : Kind → NT → Effect
  | .brace,n => (if statements n then 1 else 0,0)
  | .template,.TemplateSpans => (1,-1)
  | .template,.TemplateMiddleList => (1,0)
  | .template,_ | .paren,_ => (0,0)

def action (k : Kind) : Atom → Effect
  | .word w => physical k w
  | .token n _ => lexical k n
  | .call n _ => entry k n
  | .opt a => action k a
  | _ => (0,0)

def neutral (k : Kind) : Atom → Bool
  | .opt a => (action k a).2 == 0 && neutral k a
  | _ => true

def check (k : Kind) : List Atom → Int → Int → Bool
  | [],x,y => x == y
  | a :: rhs,x,y => neutral k a && decide ((action k a).1 ≤ x) &&
      check k rhs (x + (action k a).2) y

def verify (k : Kind) (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
    let n := NT.ofNat i
    (productions c n).all fun r => check k r.rhs (entry k n).1 ((entry k n).1 + (entry k n).2)

theorem checked (k : Kind) (c : Config) : verify k c = true := by
  rcases c with ⟨_|_,_,_|_,_,_,_⟩ <;> cases k <;> rfl

private def ordinary := [NT.BinaryIntegerLiteral,.BooleanLiteral,.DecimalBigIntegerLiteral,
  .DecimalDigit,.DecimalIntegerLiteral,.DecimalLiteral,.HexIntegerLiteral,.IdentifierName,
  .IdentifierStart,.IdentifierStartChar,.LegacyOctalIntegerLiteral,.NonDecimalIntegerLiteral,
  .NonOctalDecimalIntegerLiteral,.NonZeroDigit,.NullLiteral,.NumericLiteral,
  .OctalIntegerLiteral,.PrivateIdentifier,.RegularExpressionLiteral,.StringLiteral,.UnicodeIDStart]

private theorem inert (m : nt ∈ ordinary)
    (d : Derivation c (productions c) env [.call nt args] (input ps) []) :
    physical k (ps.map Fin.val) = (0,0) := by
  cases ps with
  | nil => cases k <;> rfl
  | cons p ps =>
    have absent (eq : p = 123 ∨ p = 125 ∨ p = 59 ∨ p = 96 ∨ p = 40 ∨ p = 41) : False := by
      have cl : ParseFailure.Closed c ordinary p := by rcases eq with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      exact ParseFailure.Closed.noStart cl d (List.contains_iff_mem.mpr m) (t := ⟨[p],false,[]⟩)
        (tail := input ps) rfl rfl
    have blocked : p.val ≠ 123 ∧ p.val ≠ 125 ∧ p.val ≠ 59 ∧ p.val ≠ 96 ∧ p.val ≠ 40 ∧ p.val ≠ 41 := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro e <;> apply absent
      · exact .inl (Fin.ext e)
      · exact .inr (.inl (Fin.ext e))
      · exact .inr (.inr (.inl (Fin.ext e)))
      · exact .inr (.inr (.inr (.inl (Fin.ext e))))
      · exact .inr (.inr (.inr (.inr (.inl (Fin.ext e)))))
      · exact .inr (.inr (.inr (.inr (.inr (Fin.ext e)))))
    cases k <;> simp [physical] <;> split <;> simp_all

theorem template (equation : productions c nt =
    [⟨[],[.chars [first],.opt (.call .TemplateCharacters []),.chars last],.always⟩])
    (d : Derivation c (productions c) env [.call nt args] (input ps) []) :
    ∃ mid, ps.map Fin.val = first :: (mid ++ last) := by
  rw [← Notation.spelling_input]
  generalize e : input ps = ts at d ⊢
  have app (a b : Stream) : spelling (a ++ b) = spelling a ++ spelling b := List.flatMap_append
  cases d with
  | call m _ sub _ next =>
    cases next
    rw [equation,List.mem_singleton] at m
    subst_vars
    generalize f : _ ++ [] = part at sub ⊢
    cases sub with
    | chars start more =>
      cases more with
      | skip tail =>
        cases tail with
        | chars final done =>
          cases done
          refine ⟨[],?_⟩
          rw [List.append_nil,app,Notation.spelling_input,Notation.spelling_input,start,final]
          rfl
      | take inner =>
        cases inner with
        | @call _ _ _ _ content _ _ _ _ _ _ _ tail =>
          cases tail with
          | chars final done =>
            cases done
            refine ⟨spelling content,?_⟩
            rw [List.append_nil,app,app,Notation.spelling_input,Notation.spelling_input,start,final]
            rfl

theorem token (syn : syntaxAtoms (.token nt args) = true)
    (d : Derivation c (productions c) env [.call nt args] (input ps) []) :
    physical k (ps.map Fin.val) = lexical k nt := by
  simp only [syntaxAtoms,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at syn
  rcases syn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try rw [inert (by decide) d]; cases k <;> rfl
  · obtain ⟨mid,eq⟩ := template (first := 96) (last := [36,123]) rfl d
    rw [eq]; cases k <;> simp [physical,lexical]
  · obtain ⟨mid,eq⟩ := template (first := 125) (last := [36,123]) rfl d
    rw [eq]; cases k <;> cases mid <;> simp [physical,lexical]
    rw [← List.cons_append,List.getLast?_append]
    rfl
  · obtain ⟨mid,eq⟩ := template (first := 125) (last := [96]) rfl d
    rw [eq]; cases k <;> cases mid <;> simp [physical,lexical]
    rw [← List.cons_append,List.getLast?_append]
    exact (by decide : (some 96 : Option Nat) ≠ some 123)
  · obtain ⟨mid,eq⟩ := template (first := 96) (last := [96]) rfl d
    rw [eq]; cases k <;> simp [physical,lexical]

end Ecma262.Grammar.Chart.Prefix.Levels
