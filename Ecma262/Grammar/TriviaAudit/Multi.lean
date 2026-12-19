module

public import Ecma262.Grammar.TriviaAudit.Delimited

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

/-- Precisely the absence of the closing marker, even in a long run
of stars. The opening marker has no special meaning in the text. -/
def Open (text : Source) := ∀ left right : Source, text ≠ left ++ 42::47::right

private theorem open_cons :
    Open (p :: tail) ↔ (p = 42 → tail.head? ≠ some 47) ∧ Open tail := by
  constructor
  · intro h
    constructor
    · rintro rfl eq
      cases tail with
      | nil => contradiction
      | cons q qs =>
        cases eq
        exact h [] qs rfl
    · exact fun left right eq => h (p::left) right (congrArg (p::·) eq)
  · rintro ⟨first,more⟩ (_|⟨q,left⟩) right eq
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact first rfl rfl
    · exact more left right (List.cons.inj eq).2

private theorem valid {flat star : Bool} :
    ValidText flat star chunk ↔
      (star = true → chunk.head? ≠ some 47) ∧
      (flat = true → containsLT chunk = false) ∧ Open chunk := by
  induction chunk generalizing star with
  | nil =>
    refine ⟨fun _ => ⟨fun _ h => by contradiction,fun _ => rfl,?_⟩,fun _ => trivial⟩
    intro left right eq
    cases left <;> contradiction
  | cons p ps ih =>
    rw [ValidText,ih,open_cons,cons,Bool.or_eq_false_iff]
    simp only [List.head?_cons,ne_eq,Option.some.injEq,beq_iff_eq]
    have clean : containsLT [p] = false ↔ ¬Line p := by rw [Bool.eq_false_iff,ne_eq,point]
    rw [clean]
    constructor
    · rintro ⟨a,b,d,e,f⟩
      exact ⟨a,fun h => ⟨b h,e h⟩,d,f⟩
    · rintro ⟨a,b,d,e⟩
      exact ⟨a,fun h => (b h).1,d,fun h => (b h).2,e⟩

private theorem standard_chars :
    Reads c [.opt (.call .MultiLineCommentChars [])] src rest ↔
      ∃ text, src = text ++ rest ∧ Open text := by
  erw [delimited_chars (flat := false) (star := false) (by simp)]
  simp [valid]

private theorem flat_chars (web : Web c) :
    Reads c [.opt (.call .SingleLineDelimitedCommentChars [])] src rest ↔
      ∃ text, src = text ++ rest ∧ containsLT text = false ∧ Open text := by
  erw [delimited_chars (flat := true) (star := false) (fun _ => web)]
  simp [valid]

theorem multi (ordinary : ¬Web c) :
    lexical c .MultiLineComment src rest ↔
      ∃ text, src = 47::42::(text ++ 42::47::rest) ∧ Open text := by
  have grammar : productions c .MultiLineComment = rulesMultiLineComment := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_right ordinary
  unfold rulesMultiLineComment at grammar
  rw [singleton grammar,seq]
  constructor
  · rintro ⟨mid,start,h⟩
    obtain ⟨last,read,endMark⟩ := (seq _).mp h
    obtain ⟨text,e,good⟩ := standard_chars.mp read
    exact ⟨_,by rw [(fixed [47,42]).mp start,e,(fixed [42,47]).mp endMark]; rfl,good⟩
  · rintro ⟨text,rfl,good⟩
    exact ⟨_,(fixed [47,42]).mpr rfl,(seq _).mpr
      ⟨_,standard_chars.mpr ⟨text,rfl,good⟩,(fixed [42,47]).mpr rfl⟩⟩

theorem flat (web : Web c) :
    lexical c .SingleLineDelimitedComment src rest ↔
      ∃ text, src = 47::42::(text ++ 42::47::rest) ∧ containsLT text = false ∧ Open text := by
  have grammar : productions c .SingleLineDelimitedComment = rulesSingleLineDelimitedComment := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_left web
  unfold rulesSingleLineDelimitedComment at grammar
  rw [singleton grammar,seq]
  constructor
  · rintro ⟨mid,start,h⟩
    obtain ⟨last,read,endMark⟩ := (seq _).mp h
    obtain ⟨text,e,good⟩ := (flat_chars web).mp read
    exact ⟨_,by rw [(fixed [47,42]).mp start,e,(fixed [42,47]).mp endMark]; rfl,good⟩
  · rintro ⟨text,rfl,good⟩
    exact ⟨_,(fixed [47,42]).mpr rfl,(seq _).mpr
      ⟨_,(flat_chars web).mpr ⟨text,rfl,good⟩,(fixed [42,47]).mpr rfl⟩⟩

private theorem equal_prefix {a b extra : Source} (valid : Open (a ++ extra))
    (eq : 42::47::rest = extra ++ 42::47::b) : rest = b := by
  rcases extra with _|⟨p,_|⟨q,tail⟩⟩
  · exact (List.cons.inj (List.cons.inj eq).2).2
  · have h := (List.cons.inj (List.cons.inj eq).2).1; contradiction
  · obtain ⟨rfl,h⟩ := List.cons.inj eq
    obtain ⟨rfl,_⟩ := List.cons.inj h
    exact False.elim (valid a tail rfl)

theorem first_close {a b : Source} (left : Open a) (right : Open b)
    (eq : a ++ 42::47::rest = b ++ 42::47::tail) : rest = tail := by
  rcases List.append_eq_append_iff.mp eq with ⟨_,rfl,e⟩|⟨_,rfl,e⟩
  · exact equal_prefix right e
  · exact (equal_prefix left e).symm

/-- No balanced-delimiter convention is used. The first closing
marker fixes the endpoint under every lexical goal. -/
theorem multi_longest (ordinary : ¬Web c) (text : Open chunk) :
    Longest c g (47::42::(chunk ++ 42::47::rest)) (47::42::(chunk ++ [42,47])) rest := by
  have grammar : productions c .Comment = rulesComment := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_right ordinary
  unfold rulesComment at grammar
  have multiHit := (multi (src := 47::42::(chunk ++ 42::47::rest)) (rest := rest) ordinary).mpr
    ⟨_,rfl,text⟩
  refine ⟨by simp,by simp,goal_comment g ((alternatives grammar).mpr (.inl multiHit)),?_,
    fun h => False.elim (ParseFailure.Closed.noLexical (slashClosed c) (by decide) h)⟩
  intro other read
  rcases slash (.inl rfl) read with hit|html|rfl
  · rcases (alternatives grammar).mp hit with good|bad
    · obtain ⟨b,eq,ok⟩ := (multi ordinary).mp good
      exact Nat.le_of_eq (congrArg List.length (first_close text ok (List.cons.inj (List.cons.inj eq).2).2))
    · obtain ⟨_,eq,_⟩ := single.mp bad
      have := (List.cons.inj (List.cons.inj eq).2).1; contradiction
  · obtain ⟨_,_,mem,_⟩ := Notation.alternative_iff.mp html
    change _ ∈ (if c.annexB && !c.moduleGoal then rulesHTMLCloseComment else []) at mem
    unfold Web at ordinary
    rw [ite_eq_right ordinary] at mem
    contradiction
  · simp; omega

private theorem first_line (web : Web c) :
    Reads c [.opt (.call .FirstCommentLine [])] src rest ↔
      ∃ text, src = text ++ rest ∧ containsLT text = false ∧ Open text := by
  rw [← flat_chars web,optional,optional]
  have grammar : productions c .FirstCommentLine = rulesFirstCommentLine := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_left web
  unfold rulesFirstCommentLine at grammar
  exact or_congr Iff.rfl (singleton grammar)

/-- Annex B assigns blocks without line terminators to a separate
production. A MultiLineComment must have a first line break and can
absorb a following HTMLCloseComment. Neither half can cross a closing
marker. -/
theorem web_multi (web : Web c) :
    lexical c .MultiLineComment src rest ↔
      ∃ first p last after, src = 47::42::(first ++ p::(last ++ 42::47::after)) ∧
        Open first ∧ containsLT first = false ∧ Line p ∧ Open last ∧
        (after = rest ∨ lexical c .HTMLCloseComment after rest) := by
  have grammar : productions c .MultiLineComment = rulesMultiLineComment_B := by
    change (if c.annexB && !c.moduleGoal then _ else _) = _
    exact ite_eq_left web
  unfold rulesMultiLineComment_B at grammar
  rw [singleton grammar,seq]
  constructor
  · rintro ⟨a,start,more⟩
    obtain ⟨b,x,more⟩ := (seq _).mp more
    obtain ⟨d,y,more⟩ := (seq _).mp more
    obtain ⟨e,z,more⟩ := (seq _).mp more
    obtain ⟨after,ending,extra⟩ := (seq _).mp more
    obtain ⟨first,eq,clean,ok⟩ := (first_line web).mp x
    obtain ⟨p,point,lt⟩ := line.mp y
    obtain ⟨last,final,good⟩ := standard_chars.mp z
    exact ⟨first,p,last,after,by rw [(fixed [47,42]).mp start,eq,point,final,
      (fixed [42,47]).mp ending]; rfl,ok,clean,lt,good,optional.mp extra⟩
  · rintro ⟨first,p,last,after,rfl,ok,clean,lt,good,extra⟩
    refine ⟨_,(fixed [47,42]).mpr rfl,(seq _).mpr
      ⟨_,(first_line web).mpr ⟨first,rfl,clean,ok⟩,?_⟩⟩
    exact (seq _).mpr ⟨_,line.mpr ⟨p,rfl,lt⟩,(seq _).mpr ⟨_,standard_chars.mpr ⟨last,rfl,good⟩,
      (seq _).mpr ⟨_,(fixed [42,47]).mpr rfl,optional.mpr extra⟩⟩⟩

theorem web_line (web : Web c) (read : lexical c .MultiLineComment (chunk ++ rest) rest) :
    containsLT chunk = true := by
  obtain ⟨fst,q,last,after,eq,_,_,lt,_,next⟩ := (web_multi web).mp read
  have h : ∃ more, after = more ++ rest := by
    rcases next with rfl|html
    · exact ⟨[],rfl⟩
    · exact suffix (body := [.call .HTMLCloseComment []]) html
  obtain ⟨more,rfl⟩ := h
  have eq' : chunk = 47::42::(fst ++ q::(last ++ 42::47::more)) :=
    List.append_cancel_right (bs := rest) (by simpa using eq)
  rw [eq',contains]
  exact ⟨q,by simp,lt⟩

end Ecma262.Grammar.TriviaAudit
