module

public import Ecma262.Grammar.HTMLComments.Block

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.LexLine
open Grammar TriviaAudit HTMLComments

variable {c : Config} {p q : CodePoint} {xs rest text mid : Source}

/-- After a mandatory final marker, the only permitted comment text is
line-terminator-free. The matched region cannot end in a line terminator. -/
private theorem marker (line : Line p) (left : Source) (nonline : ¬Line q)
    (cut : (xs ++ [p]) ++ rest = left ++ q :: (text ++ rest))
    (clean : containsLT text = false) : False := by
  have eq : xs ++ [p] = left ++ q :: text :=
    List.append_cancel_right (bs := rest) (by simpa using cut)
  have last : p ∈ q :: text := by
    rcases List.append_eq_append_iff.mp eq with ⟨_|⟨a,more⟩,_,e⟩|⟨_,_,e⟩
    · exact (List.cons.inj e).1 ▸ List.mem_cons_self ..
    · have size := congrArg List.length e
      simp only [List.length_cons,List.length_append,List.length_nil] at size
      omega
    · rw [e]; simp
  rcases List.mem_cons.mp last with rfl|inside
  · exact nonline line
  · exact Bool.false_ne_true (clean.symm.trans (contains.mpr ⟨p,inside,line⟩))

private theorem closing_marker (line : Line p) (web : Web c) (left : Source)
    (eq : (xs ++ [p]) ++ rest = left ++ mid) (read : lexical c .HTMLCloseComment mid rest) :
    False := by
  obtain ⟨pre,t,cut,_,clean⟩ := (closing web).mp read
  apply marker (q := 62) (xs := xs) (rest := rest) line (left ++ pre ++ [45,45]) (by decide) _ clean
  rw [eq,cut,List.append_assoc,List.append_assoc]
  rfl

private theorem ends_block (line : Line p)
    (eq : (xs ++ [p]) ++ rest = 47::42::(text ++ 42::47::rest)) : False := by
  apply marker (q := 47) (text := []) (xs := xs) (rest := rest) line
    (47::42::(text ++ [42])) (by decide) _ rfl
  simpa using eq

private theorem single_line (line : Line p)
    (read : lexical c .SingleLineComment ((xs ++ [p]) ++ rest) rest) : False := by
  obtain ⟨_,eq,clean⟩ := single.mp read
  exact marker (q := 47) line [47] (by decide) eq clean

/-- Includes Annex B's replacement for MultiLineComment, which may consume
an HTMLCloseComment after `*/`, and the CRLF production that can introduce
a SingleLineHTMLCloseComment. -/
theorem comment_end (line : Line p)
    (read : lexical c .Comment ((xs ++ [p]) ++ rest) rest) : False := by
  by_cases web : Web c
  · rcases (HTMLComments.comment web).mp read with many|one|start|stop|flat
    · obtain ⟨after,⟨body,eq,_,_⟩,more⟩ := multi_block web many
      rcases more with rfl|hit
      · exact ends_block line eq
      · apply closing_marker (xs := xs) line web (47::42::(body ++ [42,47])) _ hit
        simpa using eq
    · exact single_line line one
    · obtain ⟨_,eq,clean⟩ := (opening web).mp start
      exact marker (q := 45) line [60,33,45] (by decide) eq clean
    · obtain ⟨_,seq,hit⟩ := (line_close web).mp stop
      obtain ⟨chunk,eq⟩ := suffix (body := [.call .LineTerminatorSequence []]) seq
      exact closing_marker line web chunk eq hit
    · obtain ⟨_,eq,_,_⟩ := flat_block web flat
      exact ends_block line eq
  · have grammar : productions c .Comment = rulesComment := by
      change (if c.annexB && !c.moduleGoal then _ else _) = _
      exact ite_eq_right web
    unfold rulesComment at grammar
    rcases (alternatives grammar).mp read with many|one
    · obtain ⟨_,eq,_⟩ := (multi web).mp many
      exact ends_block line eq
    · exact single_line line one

/-- A discarded input element that ends in LF, CR, LS or PS consists of
that one code point. This is about lexical recognition at the stated
extent and does not assume a longest match. -/
theorem trivia_line (line : Line p)
    (read : trivia c ((xs ++ [p]) ++ rest) rest) : xs = [] := by
  rcases read with space|lt|comment|hash|html
  · cases xs with
    | nil => rfl
    | cons q ys =>
      obtain ⟨_,eq⟩ := (FormatControls.white_lexical c q ((ys ++ [p]) ++ rest) rest).mp space
      have size := congrArg List.length eq
      simp only [List.length_cons,List.length_append,List.length_nil] at size
      omega
  · obtain ⟨_,eq,_⟩ := TriviaAudit.line.mp lt
    have size := congrArg List.length eq
    simp only [List.length_cons,List.length_append,List.length_nil] at size
    exact List.length_eq_zero_iff.mp (by omega)
  · exact (comment_end line comment).elim
  · obtain ⟨_,eq,clean⟩ := hashbang.mp hash
    exact (marker (q := 33) line [35] (by decide) eq clean).elim
  · by_cases web : Web c
    · exact (closing_marker (xs := xs) line web [] rfl html).elim
    · exact (HTMLComments.disabled web (by decide) html).elim

theorem trivia_lf (read : trivia c ((xs ++ [10]) ++ rest) rest) : xs = [] :=
  trivia_line (by decide) read

end Ecma262.Runtime.DynamicEarlyAudit.LexLine
