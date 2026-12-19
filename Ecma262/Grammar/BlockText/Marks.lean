module

public import Ecma262.Grammar.ParseFailure.First

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.BlockText

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Empty text, or a sequence extended by an empty statement or a block. -/
inductive Balanced : Source → Prop where
  | nil : Balanced []
  | semi {xs : Source} (prev : Balanced xs) : Balanced (xs ++ [59])
  | block {xs ys : Source} (prev : Balanced xs) (body : Balanced ys) :
      Balanced (xs ++ (123 :: ys ++ [125]))

def Mark (p : CodePoint) : Prop := p = 59 ∨ p = 123 ∨ p = 125

theorem Balanced.marks {xs : Source} (h : Balanced xs) : ∀ p ∈ xs, Mark p := by
  induction h with
  | nil => simp
  | semi _ prev =>
    intro p m
    rcases List.mem_append.mp m with m | m
    · exact prev _ m
    · exact .inl (List.mem_singleton.mp m)
  | block _ _ prev body =>
    intro p m
    rcases List.mem_append.mp m with m | m
    · exact prev _ m
    rcases List.mem_append.mp m with m | m
    · rcases List.mem_cons.mp m with e | m
      · exact .inr (.inl e)
      · exact body p m
    · exact .inr (.inr (List.mem_singleton.mp m))

/-- The initial lexical goal excludes RightBracePunctuator. -/
theorem Balanced.initial {xs : Source} (h : Balanced xs) : xs.head? ≠ some 125 := by
  induction h with
  | nil => simp
  | @semi xs _ prev | @block xs _ _ _ prev _ =>
    cases xs <;> first | exact prev | exact (show (some 123 : Option CodePoint) ≠ some 125 by decide) | decide

variable {p : CodePoint} {c : Config} {xs : Source}

private def excluded : List NT :=
  [.WhiteSpace,.LineTerminator,.LineTerminatorSequence,.Comment,.HashbangComment,
   .MultiLineComment,.SingleLineComment,.SingleLineHTMLOpenComment,
   .SingleLineHTMLCloseComment,.SingleLineDelimitedComment,.HTMLCloseComment,
   .WhiteSpaceSequence,.SingleLineDelimitedCommentSequence,
   .IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart,.PrivateIdentifier,
   .OptionalChainingPunctuator,.DivPunctuator,.NumericLiteral,.DecimalLiteral,
   .NonDecimalIntegerLiteral,.DecimalBigIntegerLiteral,.LegacyOctalIntegerLiteral,
   .DecimalIntegerLiteral,.BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral,
   .NonOctalDecimalIntegerLiteral,.DecimalDigit,.NonZeroDigit,.StringLiteral,.Template,
   .NoSubstitutionTemplate,.TemplateHead,.RegularExpressionLiteral]

private theorem closed (c : Config) (m : Mark p) : ParseFailure.Closed c excluded p := by
  rcases m with rfl|rfl|rfl
  all_goals rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> rfl

theorem notTrivia (m : Mark p) : ¬ trivia c (p :: xs) xs := by
  rintro (d|d|d|d|d)
  all_goals exact ParseFailure.Closed.noLexical (closed c m) (nt := _) (by decide) d

theorem noHead {ρ : Env} {args : List Argument} (m : Mark p)
    (d : Derivation c (productions c) ρ [.call .TemplateHead args] (input [p]) []) : False := by
  exact ParseFailure.Closed.noStart (closed c m) d rfl (t := ⟨[p],false,[]⟩) (tail := []) rfl rfl

private def short : List NT :=
  [.InputElementDiv,.InputElementRegExp,.InputElementHashbangOrRegExp,
    .CommonToken,.Punctuator,.OtherPunctuator,.RightBracePunctuator]

private def valid (p : CodePoint) : List Atom → Bool
  | .call n _ :: rest => rest.isEmpty && (short.contains n || excluded.contains n)
  | .chars text :: rest => rest.isEmpty && match text with
     | [] => false
     | x :: xs => x != p.val || xs.isEmpty
  | _ => false

private theorem short_rules (c : Config) (m : Mark p) :
    short.all (fun n => (productions c n).all fun r => valid p r.rhs) := by
  rcases m with rfl|rfl|rfl
  all_goals rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> rfl

private theorem single (d : Derivation c (productions c) ρ body src final)
    (m : Mark p) (ok : valid p body) (eq : src = input (p :: xs)) : final = input xs := by
  induction d with
  | @chars _ _ rest ts _ ps h next _ =>
    cases rest <;> try contradiction
    cases next
    cases ps with
    | nil => rw [← h] at ok; contradiction
    | cons x ys =>
      simp [input] at eq
      rw [← h] at ok
      simp [valid,eq.1] at ok
      subst ys
      exact eq.2
  | @call nt r env args part ts rest _ row enabled sub check next ih _ =>
    cases rest <;> try contradiction
    cases next
    change (short.contains nt || excluded.contains nt) = true at ok
    rcases Bool.or_eq_true_iff.mp ok with good|bad
    · exact ih (List.all_eq_true.mp (List.all_eq_true.mp (short_rules c m) _
        (List.contains_iff_mem.mp good)) _ row) eq
    · exact False.elim (ParseFailure.Closed.noStart (closed c m) (.call (part := part) (args := args) (ρ := env) row enabled sub check .done)
        bad (t := ⟨[p],false,[]⟩) (tail := input xs) eq rfl)
  | _ => contradiction


private theorem liftLex {n child : NT}
    (row : ⟨[],[.call child []],.always⟩ ∈ productions c n)
    (found : lexical c child (p :: xs) xs) : lexical c n (p :: xs) xs := by
  obtain ⟨d⟩ := found
  exact ⟨.call (part := input [p]) (ts := input xs) row (by simp) d rfl .done⟩

private theorem punct {n : NT}
    (row : ⟨[],[.chars [p.val]],.always⟩ ∈ productions c n) : lexical c n (p :: xs) xs :=
  ⟨.call (part := input [p]) (ts := input xs) row (by simp)
    (.chars (ps := [p]) (ts := input xs) rfl .done) rfl .done⟩

private theorem recognize (first r : Bool) (m : Mark p) (initial : first = true → p ≠ 125) :
    lexical c (chooseGoal first r false).nt (p :: xs) xs := by
  by_cases closing : p = 125
  · subst p
    have eq : first = false := Bool.eq_false_iff.mpr (fun h => initial h rfl)
    subst first
    apply liftLex (child := .RightBracePunctuator)
    · cases r
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    · exact punct (.head _)
  apply liftLex (child := .CommonToken)
  · cases first <;> cases r <;> try exact .tail _ (.tail _ (.tail _ (.head _)))
    all_goals
      change _ ∈ (if c.annexB && !c.moduleGoal then rulesInputElementHashbangOrRegExp_B
        else rulesInputElementHashbangOrRegExp)
      split <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  apply liftLex (child := .Punctuator) (.tail _ (.tail _ (.head _)))
  apply liftLex (child := .OtherPunctuator) (.tail _ (.head _))
  apply punct
  rcases m with rfl | rfl | rfl
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · exact .head _
  · contradiction

/-- In the three non-template lexical goals no longer token can start
with the same punctuation, independently of the following source. -/
theorem longest (c : Config) (xs : Source) (first r : Bool) (m : Mark p)
    (initial : first = true → p ≠ 125) :
    Longest c (chooseGoal first r false) (p :: xs) [p] xs := by
  refine ⟨rfl,by simp,recognize first r m initial,?_,?_⟩
  · rintro other ⟨d⟩
    have ok : valid p [.call (chooseGoal first r false).nt []] := by
      cases first <;> cases r <;> rfl
    have eq := congrArg List.length (single d m ok (xs := xs) rfl)
    simp only [input,List.length_map] at eq
    exact Nat.le_of_eq eq.symm
  · intro num
    exact False.elim (ParseFailure.Closed.noLexical (closed c m) (nt := .NumericLiteral)
      (by decide) num)

end Ecma262.Grammar.BlockText
