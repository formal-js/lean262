module

public import Ecma262.Runtime.DynamicEarlyAuditHead
public import Ecma262.Grammar.HTMLComments.Block

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Cuts
open Grammar TriviaAudit FormatControls ASI SourceCode UTF16

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {c : Config} {base front src : Source}

private theorem flat (eq : front ++ src = base ++ [10,125])
    (clean : containsLT src = false) (long : 2 ≤ src.length) : False := by
  have tail : ∃ pre : Source, src = pre ++ [10,125] := by
    rcases List.append_eq_append_iff.mp eq with ⟨a,_,e⟩|⟨a,_,e⟩
    · exact ⟨a,e⟩
    · have len := congrArg List.length e
      simp only [List.length_cons,List.length_nil,List.length_append] at len
      have nil : a = [] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨[],by subst a; exact e.symm⟩
  obtain ⟨_,rfl⟩ := tail
  rw [TriviaAudit.append,show containsLT [10,125] = true by rfl,Bool.or_true] at clean
  contradiction

private theorem html (eq : front ++ src = base ++ [10,125]) (web : Web c)
    (hit : lexical c .HTMLCloseComment src []) : False := by
  have clean := HTMLComments.closing_clean (chunk := src) (rest := []) web (by simpa using hit)
  obtain ⟨pre,text,e,_,_⟩ := (HTMLComments.closing web).mp hit
  apply flat eq clean
  simp only [e,List.length_append,List.length_cons]
  omega

private theorem slash {text : Source}
    (eq : front ++ (47 :: 42 :: (text ++ [42,47])) = base ++ [10,125]) : False := by
  have bad := congrArg List.reverse eq
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    List.cons.injEq] at bad
  exact (by decide : (47 : CodePoint) ≠ 125) bad.1

private theorem comment (eq : front ++ src = base ++ [10,125])
    (read : lexical c .Comment src []) : False := by
  have singleCase (hit : lexical c .SingleLineComment src []) : False := by
    obtain ⟨text,rfl,clean⟩ := single.mp hit
    exact flat eq (by rw [List.append_nil,TriviaAudit.cons,TriviaAudit.cons (tail := text),clean]; rfl)
      (by simp only [List.length_cons];omega)
  by_cases web : Web c
  · rcases (HTMLComments.comment web).mp read with hit|hit|hit|hit|hit
    · obtain ⟨after,⟨text,rfl,_,_⟩,stop⟩ := HTMLComments.multi_block web hit
      rcases stop with rfl|close
      · exact slash eq
      · exact html (front := front ++ (47 :: 42 :: (text ++ [42,47])))
          (by simpa using eq) web close
    · exact singleCase hit
    · obtain ⟨text,rfl,clean⟩ := (HTMLComments.opening web).mp hit
      exact flat eq (by simp only [List.append_nil,TriviaAudit.append,clean]; rfl)
        (by simp only [List.length_append,List.length_cons,List.length_nil];omega)
    · obtain ⟨mid,line,close⟩ := (HTMLComments.line_close web).mp hit
      obtain ⟨part,rfl⟩ := suffix (body := [.call .LineTerminatorSequence []]) line
      exact html (front := front ++ part) (by rw [List.append_assoc];exact eq) web close
    · obtain ⟨text,rfl,_,_⟩ := HTMLComments.flat_block web hit
      exact slash eq
  · have grammar : productions c .Comment = rulesComment := by
      change (if c.annexB && !c.moduleGoal then _ else _) = _
      exact ite_eq_right web
    unfold rulesComment at grammar
    rcases (alternatives grammar).mp read with multiRead|one
    · obtain ⟨text,rfl,_⟩ := (multi web).mp multiRead
      exact slash eq
    · exact singleCase one

/-- No trivia production, even the web-specific multi-line comment with
an optional HTML continuation, consumes a nonempty suffix ending at the
closing brace after the required LF. -/
theorem no_final_trivia (eq : front ++ src = base ++ [10,125]) (ne : src ≠ [])
    (skip : trivia c src []) : False := by
  rcases skip with white|br|com|hash|close
  · obtain ⟨p,ps,rfl⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨w,rfl⟩ := (white_lexical ..).mp white
    have last := congrArg List.reverse eq
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.cons.injEq] at last
    rw [last.1,white_iff] at w
    exact (by decide : (125 : CodePoint).val ∉ whitePoints) w
  · obtain ⟨p,rfl,l⟩ := line.mp br
    have last := congrArg List.reverse eq
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.cons.injEq] at last
    rw [last.1] at l
    exact (by decide : ¬Line 125) l
  · exact comment eq com
  · obtain ⟨text,rfl,clean⟩ := hashbang.mp hash
    exact flat eq (by rw [List.append_nil,TriviaAudit.cons,TriviaAudit.cons (tail := text),clean]; rfl)
      (by simp only [List.length_cons];omega)
  · by_cases web : Web c
    · exact html eq web close
    · exact HTMLComments.disabled web (by decide) close


private theorem source_eq (scan : Scan c first pending gs src ts)
    (eq : front ++ src = base ++ [10,125]) (end_ok : src = [] → pending = []) :
    pending ++ src = rawTokens ts := by
  induction scan generalizing front with
  | endOfInput => rw [end_ok rfl];rfl
  | @discard _ _ _ _ chunk remaining _ _ _ step skip _ ih =>
    have nonempty : remaining ≠ [] := by
      intro he
      subst remaining
      exact no_final_trivia eq (by rw [step.parts,List.append_nil];exact step.nonempty) skip
    have later := ih (front := front ++ chunk)
      (by rw [List.append_assoc,←step.parts];exact eq) (fun bad => (nonempty bad).elim)
    rw [step.parts,←List.append_assoc]
    exact later
  | @emit _ _ _ _ chunk _ _ _ _ step _ _ ih =>
    have later := ih (front := front ++ chunk)
      (by rw [List.append_assoc,←step.parts];exact eq) (fun _ => rfl)
    rw [List.nil_append] at later
    rw [step.parts,later,←List.append_assoc]
    rfl

/-- The exact scanner source can be reconstructed without trailing
padding. This conclusion requires the LF barrier, but does not depend
on syntactic acceptance or even on which tokens were emitted. -/
theorem exact_source {k : DynamicKind} {params : List JSString} {body : JSString}
    (s : DynamicSource k params body) (lex : Lexed c g args prev first [] gs (Head.rest s) actual marks) :
    Head.rest s = rawTokens actual := by
  apply source_eq (front := []) (base := stringToCodePoints s.joined ++ [10,41,32,123,10] ++
    stringToCodePoints body) lex.scan _ (fun _ => rfl)
  simp only [Head.rest,Grammar.DynamicEarlyAudit.body_points,List.append_assoc,List.nil_append,
    List.cons_append]

end Ecma262.Runtime.DynamicEarlyAudit.Cuts
