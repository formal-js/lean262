module

public import Ecma262.Grammar.TriviaAudit.Fast
public import Ecma262.Grammar.HTMLComments.Padding
public import Ecma262.Grammar.Chart.Lexer.Longest

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit.WebFast
open HTMLComments FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {c : Config} {src chunk rest : Source} {n i : Nat}

/-- Count the maximal padding before an HTML close marker. A line break,
including one inside another block, rules out that entire continuation. -/
def marker (n : Nat) : Source → Option Nat
  | [] => none
  | p :: ps =>
    if p.val ∈ whitePoints then marker (n+1) ps
    else if p = 45 ∧ ps.take 2 = [45,62] then some n
    else if p = 47 ∧ ps.head? = some 42 then
      match closeAt 0 ps.tail with
      | none => none
      | some k =>
        if containsLT (ps.tail.take k) then none
        else marker (n+k+4) (ps.drop (k+3))
    else none
termination_by src => src.length
decreasing_by all_goals simp <;> omega

private theorem block_padding (text : Source) (clean : containsLT text = false)
    (good : Open text) (pad : Padding chunk) :
    Padding (47::42::(text ++ 42::47::chunk)) := by
  obtain ⟨white,comments,rfl,ws,b⟩ := pad
  exact ⟨[],_,rfl,by simp,.more clean good ws b⟩

theorem marker_sound {src : Source} {n i : Nat} (found : marker n src = some i) :
    ∃ pre more : Source, src = pre ++ 45::45::62::more ∧ Padding pre ∧ i = n + pre.length := by
  cases src with
  | nil => rw [marker] at found; contradiction
  | cons p ps =>
    rw [marker] at found
    split at found
    · rename_i space
      obtain ⟨pre,more,rfl,⟨w,b,rfl,ws,bs⟩,len⟩ := marker_sound found
      exact ⟨p::(w++b),more,rfl,⟨p::w,b,rfl,
        List.forall_mem_cons.mpr ⟨(white_iff _).mpr space,ws⟩,bs⟩,by simp at len ⊢;omega⟩
    split at found
    · rename_i hit
      obtain ⟨rfl,e⟩ := hit
      rcases ps with _|⟨_,_|⟨_,ps⟩⟩ <;> try contradiction
      simp at e; obtain ⟨rfl,rfl⟩ := e; cases found
      exact ⟨[],ps,rfl,⟨[],[],rfl,by simp,.nil⟩,rfl⟩
    split at found
    · rename_i start
      split at found
      · contradiction
      rename_i k m
      split at found
      · contradiction
      rename_i flat
      obtain ⟨later,more,h,pad,len⟩ := marker_sound found
      obtain ⟨rfl,head⟩ := start
      rcases ps with _|⟨q,ps⟩
      · contradiction
      cases head
      obtain ⟨eq,good⟩ := closeAt_split (src := ps) m
      change ps.drop (k+2) = _ at h
      rw [h] at eq
      refine ⟨_,more,?_,block_padding (ps.take k) (Bool.eq_false_iff.mpr flat) good pad,?_⟩
      · simp only [List.cons_append,List.append_assoc]
        exact congrArg (fun t => (47::42::t : Source)) eq
      · have := congrArg List.length eq; simp at this ⊢;omega
    · contradiction
termination_by src.length
decreasing_by all_goals subst_vars; simp <;> try omega

/-- Converse to the ordinary delimiter scan, used to exclude *all*
longer readings when the Annex B suffix scan stops without a marker. -/
theorem closeAt_open (ok : Open chunk) (rest : Source) (n : Nat) :
    closeAt n (chunk ++ 42::47::rest) = some (n + chunk.length) := by
  induction chunk generalizing n with
  | nil => simp [closeAt]
  | cons p ps ih =>
    have miss : ¬(p = 42 ∧ (ps ++ 42::47::rest).head? = some 47) := by
      rintro ⟨rfl,h⟩
      cases ps with
      | nil => exact (show (some (42 : CodePoint)) ≠ some 47 by decide) h
      | cons q qs =>
        cases h
        exact ok [] qs rfl
    rw [List.cons_append,closeAt,ite_eq_right miss,ih (fun x y eq => ok (p::x) y (congrArg (p::·) eq))]
    simp;omega

private theorem skip_white {white : Source} (space : ∀ p ∈ white, White p)
    (rest : Source) (n : Nat) : marker n (white ++ rest) = marker (n + white.length) rest := by
  induction white generalizing n with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append,marker,ite_eq_left ((white_iff _).mp (space _ (.head _))),
      ih (fun q m => space q (.tail _ m))]
    congr 1; simp;omega

theorem marker_complete (pad : Padding chunk) (rest : Source) (n : Nat) :
    ∃ i, marker n (chunk ++ 45::45::62::rest) = some i := by
  obtain ⟨ws,bs,rfl,space,b⟩ := pad
  rw [List.append_assoc,skip_white space]
  generalize n + ws.length = offset
  induction b generalizing offset with
  | nil =>
    refine ⟨offset,?_⟩
    rw [List.nil_append,marker,ite_eq_right (by decide),ite_eq_left (by exact ⟨rfl,rfl⟩)]
  | @more text white later clean ok spaces _ ih =>
    simp only [List.cons_append,List.append_assoc]
    rw [marker,ite_eq_right (by decide),ite_eq_right (by intro h;have := h.1;contradiction),
      ite_eq_left (by exact ⟨rfl,rfl⟩),List.tail_cons,closeAt_open ok]
    simp only [Nat.zero_add,List.take_left,clean,Bool.false_eq_true,ite_false]
    simp
    rw [skip_white spaces]
    exact ih _

/-- The optional continuation of the multiline production has a unique
maximal endpoint. In particular, a failed test excludes even a shorter
HTMLCloseComment, which would still be longer than the unextended block. -/
inductive Extension (c : Config) (src : Source) where
  | absent (no : ∀ rest, ¬lexical c .HTMLCloseComment src rest)
  | found (chunk rest : Source) (eq : src = chunk ++ rest)
      (read : lexical c .HTMLCloseComment src rest) (stop : EndLine rest)

def extension (web : Web c) (src : Source) : Extension c src :=
  match h : marker 0 src with
  | none => .absent (by
      intro tail hit
      obtain ⟨a,b,eq,pad,_⟩ := (closing web).mp hit
      obtain ⟨i,e⟩ := marker_complete pad (b ++ tail) 0
      rw [eq,e] at h; contradiction)
  | some i =>
    let suffix := src.drop (i+3)
    let left := suffix.takeWhile linePart
    let right := suffix.dropWhile linePart
    have spec : src = src.take i ++ 45::45::62::suffix ∧ Padding (src.take i) := by
      obtain ⟨a,b,eq,pad,len⟩ := marker_sound h
      unfold suffix
      rw [eq,len]; simp [pad]
    have eq : src = src.take i ++ 45::45::62::(left ++ right) := by
      rw [show left ++ right = suffix from List.takeWhile_append_dropWhile]
      exact spec.1
    .found (src.take i ++ 45::45::62::left) right (by simpa using eq)
      ((closing web).mpr ⟨_,_,eq,spec.2,(linePart_spec suffix).1⟩) (linePart_spec suffix).2

theorem flat_prefix (web : Web c) (text : Source) (clean : containsLT text = false)
    (good : Open text) :
    lexical c .HTMLCloseComment (47::42::(text ++ 42::47::src)) rest ↔
    lexical c .HTMLCloseComment src rest := by
  rw [closing web,closing web]
  constructor
  · rintro ⟨_,b,eq,⟨w,blocks,rfl,ws,bs⟩,no⟩
    cases w with
    | cons p ps =>
      obtain ⟨rfl,_⟩ := List.cons.inj eq
      exact False.elim ((show ¬ White 47 by rw [white_iff]; decide) (ws _ (.head _)))
    | nil =>
      cases bs with
      | nil =>
        exact False.elim ((show (47 : CodePoint) ≠ 45 by decide) (List.cons.inj eq).1)
      | @more first white later _ ok spaces next =>
        simp only [List.nil_append,List.cons_append,List.append_assoc] at eq
        have parts := first_close good ok (List.cons.inj (List.cons.inj eq).2).2
        exact ⟨white ++ later,b,by rw [List.append_assoc];exact parts,
          ⟨white,later,rfl,spaces,next⟩,no⟩
  · rintro ⟨pre,b,rfl,pad,no⟩
    exact ⟨_,b,by simp,block_padding text clean good pad,no⟩

end Ecma262.Grammar.TriviaAudit.WebFast
