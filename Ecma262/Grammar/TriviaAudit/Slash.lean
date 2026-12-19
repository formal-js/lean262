module

public import Ecma262.Grammar.TriviaAudit.Goals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

private def nonDouble := [NT.HTMLCloseComment,.WhiteSpaceSequence,.WhiteSpace,.SingleLineDelimitedComment,
  .SingleLineDelimitedCommentSequence,.SingleLineHTMLCloseComment,.SingleLineHTMLOpenComment,
  .MultiLineComment,.LineTerminatorSequence]

private def excludesDouble : List Atom → Bool
  | .call nt _ :: _ => nonDouble.contains nt
  | .opt (.call nt _) :: more => nonDouble.contains nt && excludesDouble more
  | .chars (x :: xs) :: _ => x != 47 || xs.head? == some 42
  | .char k :: _ => !k.accepts 47
  | _ => false

private theorem closed (c : Config) :
    nonDouble.all (fun nt => (productions c nt).all (fun r => excludesDouble r.rhs)) = true := by
  rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> rfl

private theorem notDouble (d : Derivation c (productions c) ρ body ts out)
    (test : excludesDouble body = true) (eq : ts = input (47::47::src)) : False := by
  induction d with
  | @chars _ _ _ _ _ ps h _ _ =>
    rw [← h] at test
    rcases ps with _|⟨p,_|⟨q,qs⟩⟩ <;> try contradiction
    all_goals simp [input] at eq; simp [excludesDouble,eq,show (47 : CodePoint).val = 47 by rfl] at test
  | char h _ _ =>
    cases eq
    simp [excludesDouble,h] at test
  | call rule _ _ _ _ ih _ =>
    have rows := List.all_eq_true.mp (closed c) _ (List.contains_iff_mem.mp test)
    exact ih (List.all_eq_true.mp rows _ rule) eq
  | @take _ a _ _ _ _ ih =>
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp test).1 eq
  | @skip _ _ _ _ a _ ih =>
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp test).2 eq
  | _ => contradiction

theorem slash (mark : p = 42 ∨ p = 47) (read : lexical c g.nt (47::p::src) rest) :
    lexical c .Comment (47::p::src) rest ∨ lexical c .HTMLCloseComment (47::p::src) rest ∨
    rest = p::src := by
  obtain ⟨j,m,sub⟩ := child g read
  rw [goals,List.mem_append] at m
  rcases m with m|m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try exact False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) sub)
    · exact .inl sub
    · exact False.elim (LexicalDeterminism.no_regexp mark sub)
    · apply Or.inr; apply Or.inr
      rcases (alternatives (body := [.chars [47]]) (other := [.chars [47,61]]) rfl).mp sub with div|eq
      · exact (List.cons.inj ((fixed [47]).mp div)).2.symm
      · have bad := (List.cons.inj (List.cons.inj ((fixed [47,61]).mp eq)).2).1
        rcases mark with rfl|rfl <;> contradiction
    · exact .inr (.inl sub)
  · split at m <;> simp at m
    subst j
    exact False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) sub)

private theorem single_or_div (read : lexical c g.nt (47::47::src) rest) :
    lexical c .SingleLineComment (47::47::src) rest ∨ rest = 47::src := by
  rcases slash (.inr rfl) read with comment|html|div
  · have all : (productions c .Comment).all (branch (.SingleLineComment :: nonDouble)) = true := by
      change (if c.annexB && !c.moduleGoal then rulesComment_B else rulesComment).all _ = true
      split <;> rfl
    obtain ⟨j,m,⟨d⟩⟩ := choose all comment
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl ⟨d⟩
    · exact False.elim (notDouble d (List.contains_iff_mem.mpr m) rfl)
  · obtain ⟨d⟩ := html
    exact False.elim (notDouble d rfl rfl)
  · exact .inr div

theorem single_longest (clean : containsLT chunk = false) (endLine : EndLine rest) :
    Longest c g (47::47::(chunk ++ rest)) (47::47::chunk) rest := by
  refine ⟨rfl,by simp,goal_comment g (comment (single.mpr ⟨_,rfl,clean⟩)),?_,
    fun h => False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) h)⟩
  intro other read
  rcases single_or_div read with sub|rfl
  · obtain ⟨text,eq,no⟩ := single.mp sub
    exact length_bound clean endLine (List.cons.inj (List.cons.inj eq).2).2 no
  · simp; omega

theorem single_forced (step : Longest c g (47::47::src) chunk rest) :
    lexical c .SingleLineComment (47::47::src) rest ∧ EndLine rest := by
  rcases single_or_div step.recognized with hit|rfl
  · exact ⟨hit,single_end step hit⟩
  · have alt : lexical c g.nt (47::47::src) src :=
      goal_comment g (comment (single.mpr ⟨[],rfl,rfl⟩))
    exact False.elim (Nat.not_succ_le_self _ (step.maximal _ alt))

end Ecma262.Grammar.TriviaAudit
