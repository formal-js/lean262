module

public import Ecma262.Runtime.DynamicEarlyAuditLexUnique
public import Ecma262.Runtime.DynamicEarlyAuditCompare
public import Ecma262.Runtime.DynamicEarlyAuditBlock
public import Ecma262.Runtime.DynamicEarlyAuditLexAdvance
public import Ecma262.Runtime.DynamicEarlyAuditEndsStart

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Compare
open Grammar ASI LexicalDeterminism
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- At this scanner position every actual match (including the probe
before ASI) remains maximal after appending the separator and body. -/
def Forward (c : Config) (src more : Source) : Prop :=
  ∀ {g chunk rest}, Longest c g src chunk rest →
    Longest c g (src ++ 10 :: 41 :: more) chunk (rest ++ 10 :: 41 :: more)

theorem forward_of_cut
    (cut : ∀ {g : Goal} {after : Source}, lexical c g.nt (src ++ 10 :: 41 :: more) after →
      ∃ rem, after = rem ++ 10 :: 41 :: more) : Forward c src more := by
  intro g chunk rest step
  apply LexBoundary.advance step
  intro after read
  obtain ⟨rem,rfl⟩ := cut (g := g) read
  simp only [List.length_append]
  exact Nat.add_le_add_right (step.maximal rem ((LexBoundary.goal g (LexBoundary.safe_lf _)).mp read)) _

theorem Forward.probe {goal : NT} (h : Forward c src more)
    (p : lookaheadAtInsertion c goal args pre false pending src chunk) :
    lookaheadAtInsertion c goal args pre false pending (src ++ 10 :: 41 :: more) chunk := by
  obtain ⟨_,_,_,_,ctx,step,keep,matchOld⟩ := p
  exact ⟨_,_,_,_,ctx,h step,mt (LexBoundary.trivia_iff (LexBoundary.safe_lf _)).mp keep,matchOld⟩

/-- The scan's remaining real tokens belong to a completed parameter
parse. Keep its initial ASI judgment as well as the current cursor. -/
def Part (c : Config) (args : List Argument) (xs : Grammar.Stream) : Prop :=
  ∃ left out bits rs, Steps c .FormalParameters args [] (left ++ xs) out bits rs ∧
    Nonempty (Parse c .FormalParameters args out)

theorem Part.tail (p : Part c args (x :: xs)) : Part c args xs := by
  obtain ⟨left,_,_,_,steps,ok⟩ := p
  exact ⟨left ++ [x],_,_,_,by rw [List.append_assoc]; exact steps,ok⟩

theorem atEnd (scan : Scan c false pending gs (10 :: 41 :: more) tokens) :
    ∃ t rest, tokens = t :: rest ∧ t.text.map Fin.val = [41] ∧ t.leading = pending ++ [10] := by
  cases scan with
  | discard step _ sub =>
    obtain ⟨rfl,rfl⟩ := (Joined.line c _ more).unique step
    cases sub with
    | discard step skip _ =>
      obtain ⟨rfl,rfl⟩ := (Joined.close c _ more).unique step
      exact (TokenAudit.FastPunctuation.keep
        (TokenAudit.FastPunctuation.safe (g := .div) (by decide) rfl) skip).elim
    | emit step _ _ =>
      obtain ⟨rfl,rfl⟩ := (Joined.close c _ more).unique step
      exact ⟨_,_,rfl,rfl,rfl⟩
  | emit step keep _ =>
    obtain ⟨rfl,rfl⟩ := (Joined.line c _ more).unique step
    exact (keep (.inr (.inl (TriviaAudit.line.mpr ⟨10,rfl,by decide⟩)))).elim


def SlashRule (c : Config) (args : List Argument) : Prop :=
  ∀ {pending gs xs tokens}, Part c args tokens →
    Scan c false pending gs (47 :: 42 :: xs) tokens → ∃ rest, trivia c (47 :: 42 :: xs) rest

theorem Part.forward (slashes : SlashRule c args) (p : Part c args tokens)
    (scan : Scan c false pending gs src tokens) (more : Source) : Forward c src more := by
  cases src with
  | nil =>
    intro g chunk rest step
    exact (Nat.not_lt_zero _ (ParseFailure.shorter step)).elim
  | cons x xs =>
    by_cases block : ∃ post, x :: xs = 47 :: 42 :: post
    · obtain ⟨_,eq⟩ := block
      cases eq
      obtain ⟨_,skip⟩ := slashes p scan
      exact forward_of_cut (fun {g _} => LexBoundary.block_suffix (g := g) skip)
    by_cases special : x.val ∈ [34,39,96,125]
    · intro step
      refine (LexUnique.extend step ?_ (LexBoundary.safe_lf _)).1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at special
      rcases special with h|h|h|h
      · exact .inl (congrArg some (Fin.ext h))
      · exact .inr (.inl (congrArg some (Fin.ext h)))
      · exact .inr (.inr (.inl (congrArg some (Fin.ext h))))
      · exact .inr (.inr (.inr (congrArg some (Fin.ext h))))
    have guard := LexBoundary.StartGuard.of_head special (fun post eq => block ⟨post,eq⟩)
    exact forward_of_cut (fun {g _} => guard.recognition (g := g))

theorem observed (slashes : SlashRule c args)
    (short : Scan c false pending gs src xs) (p : Part c args xs)
    (long : Scan c false pending hs (src ++ 10 :: 41 :: more) ys)
    (t : Token) : Stable t xs ys := by
  generalize eq : false = first at short
  induction short generalizing hs ys with
  | endOfInput =>
    obtain ⟨u,tail,rfl,word,_⟩ := atEnd long
    intro pair
    apply Bool.eq_iff_iff.mpr
    have ne : u.text.map Fin.val ≠ pair.second := by rw [word]; cases pair <;> decide
    simp [Pair.match_iff,ne]
  | discard step skip next ih =>
    subst eq
    have big := p.forward slashes (.discard step skip next) more step
    have triviaBig := (LexBoundary.trivia_iff (LexBoundary.safe_lf (41 :: more))).mpr skip
    generalize e : _ ++ 10 :: 41 :: more = full at long big triviaBig
    cases long with
    | endOfInput => exact (Nat.not_lt_zero _ (ParseFailure.shorter big)).elim
    | discard other _ tail =>
      obtain ⟨rfl,rfl⟩ := trivia_agrees big other triviaBig
      exact ih p tail rfl
    | emit other keep _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees big other triviaBig
      exact (keep triviaBig).elim
  | @emit _ _ _ src chunk rest _ _ _ step keep next _ =>
    subst eq
    have big := p.forward slashes (.emit step keep next) more step
    have keepBig := mt (LexBoundary.trivia_iff (LexBoundary.safe_lf (41 :: more))).mp keep
    generalize e : src ++ 10 :: 41 :: more = full at long big keepBig
    cases long with
    | endOfInput => exact (Nat.not_lt_zero _ (ParseFailure.shorter big)).elim
    | discard other skip _ =>
      obtain ⟨_,rfl⟩ := trivia_agrees other big skip
      exact (keepBig skip).elim
    | @emit _ _ _ _ text _ _ _ _ other _ _ =>
      by_cases same : chunk = text
      · subst text; exact stable_cons _ _ _ _
      · have left := Ecma262.Grammar.LexicalDeterminism.mark_second (u := ⟨chunk,false,[]⟩) (Chart.StableGoal.changed big other same)
        have right := Ecma262.Grammar.LexicalDeterminism.mark_second (u := ⟨text,false,[]⟩) (Chart.StableGoal.changed other big (Ne.symm same))
        intro pair
        apply Bool.eq_iff_iff.mpr
        simp [Pair.match_iff,left,right]

end Ecma262.Runtime.DynamicEarlyAudit.Compare
