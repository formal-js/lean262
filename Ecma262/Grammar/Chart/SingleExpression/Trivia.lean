module

public import Ecma262.Grammar.Chart.Source

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.SingleExpression
open ASI

variable {c : Config} {src chunk rest : Source} {first : Bool} {args : List Argument}
    {before tokens : Stream} {marks : List Bool}

/-- The contexts of discarded trivia are proof-only. Preserve every
code point on the next emitted token, including comments and line breaks. -/
structure Skipped (c : Config) (first : Bool) (src : Source) where
  leading : Source
  rest : Source
  initial : Bool
  lift : ∀ {before args pending gs tokens marks},
    Lexed c .Script args before initial (pending ++ leading) gs rest tokens marks →
      ∃ cs, Lexed c .Script args before first pending cs src tokens marks

private def Prefix (c : Config) (first : Bool) (src : Source)
    (initial : Bool) (rev rest : Source) : Prop :=
  ∀ {before args pending gs tokens marks},
    Lexed c .Script args before initial (pending ++ rev.reverse) gs rest tokens marks →
      ∃ cs, Lexed c .Script args before first pending cs src tokens marks

theorem extend (lift : Prefix c first src initial rev rest)
    (h : Longest c (chooseGoal initial false false) rest chunk tail)
    (discard : trivia c rest tail) : Prefix c first src false (chunk.reverse ++ rev) tail := by
  intro before args pending gs tokens marks lex
  obtain ⟨_,_,ctx⟩ := StableGoal.context c .Script args before initial
  apply lift
  refine .discard (gs := gs) ctx (TriviaAudit.transfer_trivia h discard _ _) discard ?_
  simpa only [List.reverse_append,List.reverse_reverse,List.append_assoc] using lex

/-- Keep the accumulated trivia reversed to handle arbitrarily many
short segments in a tail call. A structural budget of one iteration per
code point suffices since every matched element is nonempty. An early
stop can only decline the specialized parse. -/
def skip (c : Config) (first : Bool) (src : Source) : Skipped c first src :=
  let rec go (initial : Bool) (rev rest : Source) (lift : Prefix c first src initial rev rest) :
      Source → Skipped c first src
    | [] => ⟨rev.reverse,rest,initial,lift⟩
    | _::budget =>
      match TriviaAudit.fastTrivia c (chooseGoal initial false false) rest with
      | some (.found part tail step (.isTrue discard)) =>
        go false (part.reverse ++ rev) tail (extend lift step discard) budget
      | _ => ⟨rev.reverse,rest,initial,lift⟩
  go first [] src (fun {_ _ _ gs _ _} lex => ⟨gs,by simpa using lex⟩) src

theorem Skipped.close (s : Skipped c first src)
    (after : ∃ gs, Lexed c .Script args before s.initial s.leading gs s.rest tokens marks) :
    ∃ gs, Lexed c .Script args before first [] gs src tokens marks := by
  obtain ⟨_,after⟩ := after
  exact s.lift (pending := []) after

end Ecma262.Grammar.Chart.SingleExpression
