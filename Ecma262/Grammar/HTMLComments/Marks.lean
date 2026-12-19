module

public import Ecma262.Grammar.HTMLComments.Goals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.HTMLComments
open TriviaAudit FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

private theorem mark_lex (mark : p = 60 ∨ p = 45)
    (read : lexical c g.nt (p::src) rest) :
    lexical c .CommonToken (p::src) rest ∨ lexical c .SingleLineHTMLOpenComment (p::src) rest ∨
      (g = .initial ∧ lexical c .HTMLCloseComment (p::src) rest) := by
  have blocked := mark_closed c mark
  let choices : List NT := [.WhiteSpace,.LineTerminator,.Comment,.CommonToken,.RightBracePunctuator,
    .TemplateSubstitutionTail,.RegularExpressionLiteral,.DivPunctuator,.HashbangComment] ++
    if g = .initial then [.HTMLCloseComment] else []
  have rows : (productions c g.nt).all (branch choices) = true := by
    cases g <;> try rfl
    change (if c.annexB && !c.moduleGoal then rulesInputElementHashbangOrRegExp_B
      else rulesInputElementHashbangOrRegExp).all _ = true
    split <;> rfl
  obtain ⟨j,m,h⟩ := choose rows read
  unfold choices at m
  rw [List.mem_append] at m
  rcases m with m|m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try exact False.elim (ParseFailure.Closed.noLexical blocked (by decide) h)
    · have all : (productions c .Comment).all
          (branch (.SingleLineHTMLOpenComment::nonMark)) = true := by
        change (if c.annexB && !c.moduleGoal then rulesComment_B else rulesComment).all _ = true
        split <;> rfl
      obtain ⟨k,mem,x⟩ := choose all h
      rcases List.mem_cons.mp mem with rfl|other
      · exact .inr (.inl x)
      · exact False.elim (ParseFailure.Closed.noLexical blocked other x)
    · exact .inl h
  · split at m <;> simp at m
    subst j
    exact .inr (.inr ⟨by assumption,h⟩)

private theorem short_bound {s : Source} (ordinary : lexical c .CommonToken (p::s) tail)
    (mark : p = 60 ∨ p = 45) (limit : (if p == 60 then 3 else 2) + rest.length ≤ (p::s).length) :
    rest.length ≤ tail.length := by
  have bound := punctuation mark ordinary
  omega

theorem open_longest (web : Web c) (g : Goal) (clean : containsLT chunk = false)
    (stop : EndLine rest) :
    Longest c g ([60,33,45,45] ++ (chunk ++ rest)) ([60,33,45,45] ++ chunk) rest := by
  have hit := (opening (src := [60,33,45,45] ++ (chunk ++ rest)) (rest := rest) web).mpr
    ⟨chunk,rfl,clean⟩
  refine ⟨by simp,by simp,goal_comment g ((comment web).mpr (.inr (.inr (.inl hit)))),?_,
    fun h => False.elim (ParseFailure.Closed.noLexical (mark_closed c (.inl rfl)) (by decide) h)⟩
  intro tail read
  rcases mark_lex (.inl rfl) read with common|html|⟨_,close⟩
  · exact short_bound common (.inl rfl) (by simp; omega)
  · obtain ⟨other,eq,no⟩ := (opening web).mp html
    exact length_bound clean stop (List.append_cancel_left (as := [60,33,45,45]) eq) no
  · have blocked : ParseFailure.Closed c (.HTMLCloseComment::nonMark) 60 := by
      rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> rfl
    exact False.elim (ParseFailure.Closed.noLexical blocked (.head _) close)

theorem close_longest (web : Web c) (clean : containsLT chunk = false)
    (stop : EndLine rest) :
    Longest c .initial (45::45::62::(chunk ++ rest)) (45::45::62::chunk) rest := by
  have blank : Padding [] := ⟨[],[],rfl,by simp,.nil⟩
  refine ⟨rfl,by simp,initial web ((closing web).mpr ⟨[],chunk,rfl,blank,clean⟩),?_,
    fun h => False.elim (ParseFailure.Closed.noLexical (mark_closed c (.inr rfl)) (by decide) h)⟩
  intro tail read
  rcases mark_lex (.inr rfl) read with common|html|⟨_,close⟩
  · exact short_bound common (.inr rfl) (by simp; omega)
  · obtain ⟨_,eq,_⟩ := (opening web).mp html
    have bad := (List.cons.inj eq).1; contradiction
  · obtain ⟨part,eq⟩ := suffix (body := [.call .HTMLCloseComment []]) close
    have no := closing_clean web (chunk := part) (rest := tail) (eq ▸ close)
    exact length_bound (chunk := 45::45::62::chunk) (by exact clean) stop eq no

theorem operator_close (late : g = .initial → ¬Web c) (read : lexical c g.nt (45::45::62::src) rest) :
    lexical c .CommonToken (45::45::62::src) rest ∧
    (45::45::62::src : Source).length ≤ 2 + rest.length := by
  rcases mark_lex (.inr rfl) read with common|html|⟨eq,_⟩
  · exact ⟨common,punctuation (.inr rfl) common⟩
  · have no : ParseFailure.Closed c (.SingleLineHTMLOpenComment::nonMark) 45 := by
      rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> rfl
    exact False.elim (ParseFailure.Closed.noLexical no (.head _) html)
  · rename_i h
    exact False.elim (disabled (late eq) (by decide) h)

theorem noninitial_close (late : g ≠ .initial) (read : lexical c g.nt (45::45::62::src) rest) :
    lexical c .CommonToken (45::45::62::src) rest ∧
    (45::45::62::src : Source).length ≤ 2 + rest.length :=
  operator_close (fun eq => False.elim (late eq)) read

end Ecma262.Grammar.HTMLComments
