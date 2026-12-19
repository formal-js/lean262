module

public import Ecma262.Grammar.HTMLComments.Padding

@[expose] public section

namespace Ecma262.Grammar.HTMLComments
open TriviaAudit FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

open ASI

variable {goal : NT} {args : List Argument} {before ts : Stream} {first r t : Bool}
    {pending : Source} {gs : List (Bool × Bool)} {marks : List Bool} {token : Token}

/-- Two minus signs starting a bare close marker after the initial
position form a decrement punctuator. HTMLCloseComment alone is not a
choice there and cannot mask this token as trivia. -/
theorem decrement_of (late : g = .initial → ¬Web c) (src : Source) :
    Longest c g (45::45::62::src) [45,45] (62::src) ∧ ¬trivia c (45::45::62::src) (62::src) := by
  have common : ⟨[],[.call .CommonToken []],.always⟩ ∈ productions c g.nt := by
    cases g <;> try exact .tail _ (.tail _ (.tail _ (.head _)))
    change _ ∈ (if c.annexB && !c.moduleGoal then rulesInputElementHashbangOrRegExp_B
      else rulesInputElementHashbangOrRegExp)
    split <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  have read : lexical c g.nt (45::45::62::src) (62::src) := by
    refine ⟨Derivation.call (part := input [45,45]) (ts := input (62::src)) common (by simp) ?_ rfl .done⟩
    refine Derivation.call (part := input [45,45]) (ts := input (62::src)) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [45,45]) (ts := input (62::src)) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [45,45]) (ts := input (62::src))
      (r := ⟨[],[.chars [45,45]],.always⟩)
      (List.getElem_mem (l := rulesOtherPunctuator) (n := 23) (by decide))
      (by simp) (.chars (ps := [45,45]) (ts := input (62::src)) rfl .done) rfl .done
  have bad : ParseFailure.Closed c (.Comment::.SingleLineHTMLOpenComment::nonMark) 45 := by
    rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> rfl
  refine ⟨⟨rfl,by simp,read,?_,fun h => False.elim (ParseFailure.Closed.noLexical bad
    (by decide) h)⟩,?_⟩
  · intro other hit
    have bound := (operator_close late hit).2
    simp at bound ⊢;omega
  · rintro (h|h|h|h|h)
    all_goals try exact ParseFailure.Closed.noLexical bad (by decide) h
    by_cases web : Web c
    · obtain ⟨pre,text,eq,_⟩ := (closing web).mp h
      have len := congrArg List.length eq
      simp at len; omega
    · exact disabled web (by decide) h

theorem decrement (late : g ≠ .initial) (c : Config) (src : Source) :
    Longest c g (45::45::62::src) [45,45] (62::src) ∧ ¬trivia c (45::45::62::src) (62::src) :=
  decrement_of (fun eq => False.elim (late eq)) src

theorem initial_asi (web : Web c) (hit : lexical c .HTMLCloseComment (chunk ++ rest) rest)
    (stop : EndLine rest) :
    Lexed c goal args before true pending ((r,t)::gs) (chunk ++ rest) ts marks ↔
      lexicalContext c goal args before true r t ∧
      Lexed c goal args before false (pending ++ chunk) gs rest ts marks :=
  discard (initial_longest web hit stop) (.inr (.inr (.inr (.inr hit))))

theorem open_asi (web : Web c) (clean : containsLT chunk = false) (stop : EndLine rest) :
    Lexed c goal args before first pending ((r,t)::gs) ([60,33,45,45] ++ (chunk ++ rest)) ts marks ↔
      lexicalContext c goal args before first r t ∧
      Lexed c goal args before false (pending ++ ([60,33,45,45] ++ chunk)) gs rest ts marks :=
  discard (open_longest web _ clean stop) (.inr (.inr (.inl
    ((comment web).mpr (.inr (.inr (.inl ((opening web).mpr ⟨chunk,rfl,clean⟩))))))))

theorem line_asi (web : Web c)
    (hit : lexical c .SingleLineHTMLCloseComment (chunk ++ rest) rest)
    (stop : EndLine rest) :
    Lexed c goal args before first pending ((r,t)::gs) (chunk ++ rest) ts marks ↔
      lexicalContext c goal args before first r t ∧
      Lexed c goal args before false (pending ++ chunk) gs rest ts marks :=
  discard (line_longest web _ hit stop) (.inr (.inr (.inl
    ((comment web).mpr (.inr (.inr (.inr (.inl hit))))))))

/-- The SingleLineHTMLCloseComment is treated as a line break. The
additional text is preserved as leading source, not as a token. -/
theorem line_before (web : Web c)
    (hit : lexical c .SingleLineHTMLCloseComment (chunk ++ rest) rest) (stop : EndLine rest)
    (scan : Lexed c goal args before first pending ((r,t)::gs) (chunk ++ rest) (token::ts) marks) :
    token.lineBefore = true ∧ ∃ later, token.leading = (pending ++ chunk) ++ later := by
  have more := ((line_asi web hit stop).mp scan).2
  obtain ⟨later,eq,flag⟩ := next more.scan
  exact ⟨by rw [flag,TriviaAudit.append,as_line web hit];simp,_,eq⟩

theorem restricted (web : Web c)
    (hit : lexical c .SingleLineHTMLCloseComment (chunk ++ rest) rest) (stop : EndLine rest)
    (scan : Lexed c goal args before first pending ((r,t)::gs) (chunk ++ rest) (token::ts) marks)
    (site : restrictedToken c goal args before token ts)
    (nonempty : role ≠ SemicolonRole.emptyStatement) (separator : role ≠ .forSeparator) :
    BeforeToken c goal args before token ts role := by
  apply BeforeToken.restricted site
  rw [(line_before web hit stop scan).1]
  cases role <;> first | contradiction | rfl

end Ecma262.Grammar.HTMLComments
