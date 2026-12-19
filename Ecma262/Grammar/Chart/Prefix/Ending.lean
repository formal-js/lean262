module

public import Ecma262.Grammar.ParseFailure.First

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix.Ending
open ASI ParseFailure

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-!
The preceding token at a restricted gap always comes from a fixed keyword
or the end of an expression or parameter list. In particular a comma at
the end of a line rules out *every* gap, even if an earlier identifier was
spelled "await". Check this against all the generated productions.
-/

private def barriers : List CodePoint :=
  [44,59,123,40,91,58,61,63,33,37,38,42,43,45,60,62,94,124,126]

private def lexical : List NT :=
  [.BinaryIntegerLiteral,.BooleanLiteral,.DecimalBigIntegerLiteral,.DecimalDigit,
   .DecimalIntegerLiteral,.DecimalLiteral,.HexIntegerLiteral,.IdentifierName,
   .IdentifierStart,.IdentifierStartChar,.LegacyOctalIntegerLiteral,.NonDecimalIntegerLiteral,
   .NonOctalDecimalIntegerLiteral,.NonZeroDigit,.NullLiteral,.NumericLiteral,
   .OctalIntegerLiteral,.PrivateIdentifier,.RegularExpressionLiteral,.StringLiteral,
   .UnicodeIDStart,.NoSubstitutionTemplate,.TemplateTail]

private theorem lexical_closed (c : Config) :
    barriers.all (Closed c lexical) = true := by rfl

private def possibleLast : List Nat → Bool
  | [n] => !(barriers.any fun x => x.val == n)
  | _ => true

def possible (before : Stream) : Bool :=
  before.getLast?.any fun t => possibleLast (t.text.map Fin.val)

private theorem token (d : Derivation c (productions c) env [.call nt args] (input ps) [])
    (safe : lexical.contains nt) : possibleLast (ps.map Fin.val) := by
  cases ps with
  | nil => rfl
  | cons p more =>
    cases more with
    | cons => rfl
    | nil =>
      simp only [List.map_cons,List.map_nil,possibleLast,Bool.not_eq_true',Bool.eq_false_iff]
      intro h
      obtain ⟨x,mem,eq⟩ := List.any_eq_true.mp h
      obtain rfl : x = p := Fin.ext (beq_iff_eq.mp eq)
      exact Closed.noStart (List.all_eq_true.mp (lexical_closed c) _ mem) d safe
        (t := ⟨[x],false,[]⟩) (tail := []) (suffix := []) rfl rfl

/-- Closed under the final atoms of all actual alternatives. The initial
members are the nonterminals immediately preceding no-LineTerminator. -/
private def endings : List NT :=
  [.LeftHandSideExpression,.CoverAwaitExpressionAndAwaitUsingDeclarationHead,
   .ArrowParameters,.CoverCallExpressionAndAsyncArrowHead,.AsyncArrowBindingIdentifier,
   .NewExpression,.CallExpression,.OptionalExpression,.UnaryExpression,.BindingIdentifier,
   .CoverParenthesizedExpressionAndArrowParameterList,.Arguments,.MemberExpression,
   .SuperCall,.ImportCall,.TemplateLiteral,.OptionalChain,.UpdateExpression,.Identifier,
   .PrimaryExpression,.SuperProperty,.MetaProperty,.SubstitutionTemplate,
   .IdentifierReference,.Literal,.ArrayLiteral,.ObjectLiteral,.FunctionExpression,
   .ClassExpression,.GeneratorExpression,.AsyncFunctionExpression,.AsyncGeneratorExpression,
   .NewTarget,.ImportMeta,.TemplateSpans,.ClassTail]

private def safeEnd : Atom → Bool
  | .word w => possibleLast w
  | .token n _ => lexical.contains n
  | .call n _ => endings.contains n
  | _ => false

private def certified (body : List Atom) := body.getLast?.any safeEnd

private theorem closed (c : Config) :
    endings.all (fun nt => (productions c nt).all (fun r => certified r.rhs)) = true := by
  rfl

private theorem append (part : Stream) (ok : possible before) : possible (part ++ before) := by
  cases before with
  | nil => contradiction
  | cons t ts =>
    unfold possible at ok ⊢
    rw [List.getLast?_append]
    cases h : (t :: ts).getLast? <;> rw [h] at ok
    · contradiction
    · exact ok

private theorem tail (ok : certified (a :: body)) :
    body = [] ∧ safeEnd a ∨ certified body := by
  cases body with
  | nil => exact .inl ⟨rfl,ok⟩
  | cons => exact .inr ok

private theorem combine (d : Derivation c (productions c) env body ts rest)
    (ok : certified (a :: body)) (chunk : Stream) (this : safeEnd a → possible chunk)
    (next : certified body → possible (d.forest.flatMap Node.span)) :
    possible (chunk ++ d.forest.flatMap Node.span) := by
  rcases tail ok with ⟨rfl,one⟩|more
  · cases d
    simpa [Derivation.forest] using this one
  · exact append _ (next more)

private theorem recognized (d : Derivation c (productions c) env body ts rest)
    (ok : certified body) : possible (d.forest.flatMap Node.span) := by
  induction d with
  | done => contradiction
  | chars _ next ih | char _ next ih =>
    exact combine next ok _ (by intro h; contradiction) ih
  | word text next ih =>
    refine combine next ok _ ?_ ih
    simp [possible,safeEnd,Node.span,text]
  | token sub next _ ih =>
    exact combine next ok _ (fun m => token sub m) ih
  | call mem _ sub _ next ih later =>
    refine combine next ok _ ?_ later
    intro m
    have rules := List.all_eq_true.mp (closed c) _ (List.contains_iff_mem.mp m)
    have yes := ih (List.all_eq_true.mp rules _ mem)
    rwa [List.append_cancel_right sub.forest_span] at yes
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    exact ih ((tail ok).resolve_left (by rintro ⟨_,h⟩; contradiction))
  | @take _ _ body _ _ _ ih =>
    have more := (tail ok).resolve_left (by rintro ⟨_,h⟩; contradiction)
    cases body with
    | nil => contradiction
    | cons => exact ih more

private def guarded : Bool → List Atom → Bool
  | _, [] => true
  | lead, a :: more =>
    (match a, more with | .noLT, _::_ => lead | _, _ => true) &&
      guarded (safeEnd a) more

private theorem rules (c : Config) (nt : NT) :
    (productions c nt).all (fun r => guarded false r.rhs) := by
  cases nt <;> first | rfl | (rcases c with ⟨_|_,_|_,_|_,_|_,_,_⟩ <;> rfl)

private theorem reached (path : Reaches c t rest env parent body before role gap kind)
    (ok : guarded lead body) (hit : gap = true) :
    possible before ∨ (lead = true ∧ before = []) := by
  induction path generalizing lead with
  | word | token => contradiction
  | prior past _ ih =>
    rcases ih (Bool.and_eq_true_iff.mp ok).2 hit with yes|⟨trigger,rfl⟩
    · exact .inl (append _ yes)
    obtain ⟨d⟩ := past
    have valid := recognized d trigger
    rw [List.append_cancel_right d.forest_span] at valid
    exact .inl (by simpa using valid)
  | @take _ _ a _ _ _ _ _ _ ih =>
    have safe : guarded false [a] := by cases a <;> rfl
    exact .inl ((ih safe hit).resolve_right (by simp))
  | call mem _ _ _ ih =>
    exact .inl ((ih (List.all_eq_true.mp (rules c _) _ mem) hit).resolve_right (by simp))
  | restricted => exact .inr ⟨(Bool.and_eq_true_iff.mp ok).1,rfl⟩

theorem necessary (hit : restrictedToken c goal args before t rest) : possible before := by
  obtain ⟨_,_,path⟩ := hit
  exact (reached (lead := false) path rfl rfl).resolve_right (by simp)

end Ecma262.Grammar.Chart.Prefix.Ending
