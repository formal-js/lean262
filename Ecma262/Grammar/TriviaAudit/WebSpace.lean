module

public import Ecma262.Grammar.TriviaAudit.WebFast.Closing

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit
open Chart FormatControls HTMLComments

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace WebSpace
variable {c : Config} {g : Goal} {src rest : Source} {p : CodePoint}

/-- Every successful branch supplies both the maximal recognized input
element and its exact justification for being discarded. -/
structure Skip (c : Config) (g : Goal) (src : Source) where
  chunk : Source
  rest : Source
  step : Longest c g src chunk rest
  trivia : Grammar.trivia c src rest

def Skip.lexeme (s : Skip c g src) : Lexeme c g src :=
  .found s.chunk s.rest s.step (.isTrue s.trivia)

/-- In the initial lexical goal, whitespace is a one-point input element
exactly when no HTML close comment starts there. -/
theorem white_initial (web : Web c) (w : White p) :
    Longest c .initial (p::src) [p] src ↔
      ∀ tail, ¬lexical c .HTMLCloseComment (p::src) tail := by
  constructor
  · intro best tail alt
    have bound := best.maximal tail (initial web alt)
    obtain ⟨a,b,eq,_⟩ := (closing web).mp alt
    have len := congrArg List.length eq
    simp at len
    omega
  · intro no
    have ordinary := white_longest c .div w src (by simp)
    refine ⟨rfl,by simp,white_alternative c .initial w src,?_,ordinary.afterNumber⟩
    intro tail alt
    rcases white_trivia (g := .initial) w alt with hit|lt|commentHit|hash|close
    · rw [((white_lexical c p src tail).mp hit).2]
      exact Nat.le_refl _
    · obtain ⟨q,e,_⟩ := line.mp lt
      rw [(List.cons.inj e).2]
      exact Nat.le_refl _
    · exact ordinary.maximal _ (goal_comment .div commentHit)
    · obtain ⟨_,e,_⟩ := hashbang.mp hash
      obtain ⟨rfl,_⟩ := List.cons.inj e
      exact False.elim ((show ¬ White 35 by rw [white_iff];decide) w)
    · exact False.elim (no _ close)

private def whiteStart (web : Web c) (p : CodePoint) (src : Source) (w : White p) :
    Skip c .initial (p::src) :=
  match WebFast.extension web (p::src) with
  | .absent no => ⟨[p],src,(white_initial web w).mpr no,
      .inl ((white_lexical c p src src).mpr ⟨w,rfl⟩)⟩
  | .found chunk rest eq hit stop =>
    ⟨chunk,rest,by rw [eq] at hit ⊢;exact initial_longest web hit stop,
      .inr (.inr (.inr (.inr hit)))⟩

def whiteSkip (web : Web c) (g : Goal) (p : CodePoint) (src : Source) (w : White p) :
    Skip c g (p::src) :=
  if early : g = .initial then early.symm ▸ whiteStart web p src w
  else ⟨[p],src,white_longest c g w src (fun h => False.elim (early h)),
    .inl ((white_lexical c p src src).mpr ⟨w,rfl⟩)⟩

/-- The CRLF pair is consumed together only on the longer reading.
Otherwise LineTerminator itself consumes just the CR. -/
private def lineAfter (web : Web c) (g : Goal) (p : CodePoint) (src : Source) (h : Line p)
    (first after : Source) (eq : p::src = first ++ after)
    (seq : lexical c .LineTerminatorSequence (p::src) after) : Skip c g (p::src) :=
  match WebFast.extension web after with
  | .absent no =>
    ⟨[p],src,(plain_line web g h).mpr (by
      intro tail other
      obtain ⟨mid,seq',hit⟩ := (line_close web).mp other
      cases sequence_unique seq seq'
      exact no tail hit),.inr (.inl (line.mpr ⟨p,rfl,h⟩))⟩
  | .found chunk rest parts hit stop =>
    have read := (line_close web).mpr ⟨after,seq,hit⟩
    have split : p::src = (first ++ chunk) ++ rest := by rw [eq,parts,List.append_assoc]
    ⟨first ++ chunk,rest,by rw [split] at read ⊢;exact line_longest web g read stop,
      .inr (.inr (.inl ((HTMLComments.comment web).mpr (.inr (.inr (.inr (.inl read)))))))⟩

def lineSkip (web : Web c) (g : Goal) (p : CodePoint) (src : Source) (h : Line p) :
    Skip c g (p::src) :=
  if crlf : p = 13 ∧ src.head? = some 10 then
    have eq : p::src = 13::10::src.tail := by
      obtain ⟨rfl,head⟩ := crlf
      cases src <;> cases head; rfl
    lineAfter web g p src h [13,10] src.tail eq (sequence.mpr (.inr eq))
  else lineAfter web g p src h [p] src rfl
    (sequence.mpr (.inl ⟨p,rfl,h,fun cr lf => crlf ⟨cr,lf⟩⟩))

private def opened (web : Web c) (g : Goal) (tail : Source) :
    Skip c g (60::33::45::45::tail) :=
  let left := tail.takeWhile linePart
  let right := tail.dropWhile linePart
  have eq : left ++ right = tail := List.takeWhile_append_dropWhile
  have spec := linePart_spec tail
  have hit := (opening (src := 60::33::45::45::tail) (rest := right) web).mpr
    ⟨left,by rw [eq];rfl,spec.1⟩
  ⟨60::33::45::45::left,right,eq ▸ open_longest web g spec.1 spec.2,
    .inr (.inr (.inl ((HTMLComments.comment web).mpr (.inr (.inr (.inl hit))))))⟩

private def closed (web : Web c) (tail : Source) :
    Skip c .initial (45::45::62::tail) :=
  let left := tail.takeWhile linePart
  let right := tail.dropWhile linePart
  have eq : left ++ right = tail := List.takeWhile_append_dropWhile
  have spec := linePart_spec tail
  have hit := (closing (src := 45::45::62::tail) (rest := right) web).mpr
    ⟨[],left,by rw [eq];rfl,⟨[],[],rfl,by simp,.nil⟩,spec.1⟩
  ⟨45::45::62::left,right,eq ▸ close_longest web spec.1 spec.2,
    .inr (.inr (.inr (.inr hit)))⟩

def scan (c : Config) (g : Goal) : (src : Source) → Option (Skip c g src)
  | [] => none
  | p::src =>
    if web : (c.annexB && !c.moduleGoal) = true then
      if lt : Line p then some (lineSkip web g p src lt)
      else if white : p.val ∈ whitePoints then
        some (whiteSkip web g p src ((white_iff _).mpr white))
      else if mark : p = 60 ∧ src.take 3 = [33,45,45] then
        have eq : p::src = 60::33::45::45::src.drop 3 := by
          rw [mark.1,show 33::45::45::src.drop 3 = [33,45,45] ++ src.drop 3 from rfl,
            ← mark.2,List.take_append_drop]
        some (eq.symm ▸ opened web g (src.drop 3))
      else if mark : p = 45 ∧ g = .initial ∧ src.take 2 = [45,62] then
        have eq : p::src = 45::45::62::src.drop 2 := by
          rw [mark.1,show 45::62::src.drop 2 = [45,62] ++ src.drop 2 from rfl,
            ← mark.2.2,List.take_append_drop]
        some (by rw [eq,mark.2.1];exact closed web (src.drop 2))
      else none
    else none

end WebSpace

/-- Web-script trivia beginning with a line terminator, whitespace, or
HTML marker. Blocks starting at '/' are handled by webFast. In later
positions bare '-->' remains available for operator tokenization. -/
def webSpace (c : Config) (g : Goal) (src : Source) : Option (Lexeme c g src) :=
  (WebSpace.scan c g src).map WebSpace.Skip.lexeme

theorem webSpace_iff {c : Config} {g : Goal} {p : CodePoint} {src : Source} :
    (webSpace c g (p::src)).isSome = true ↔ Web c ∧
    (Line p ∨ White p ∨ (p = 60 ∧ src.take 3 = [33,45,45]) ∨
      (p = 45 ∧ g = .initial ∧ src.take 2 = [45,62])) := by
  rw [webSpace,Option.isSome_map,WebSpace.scan,Web,white_iff]
  split
  · rename_i web
    simp only [web,true_and]
    split
    · exact iff_of_true rfl (.inl (by assumption))
    rename_i noLine
    simp only [noLine,false_or]
    split
    · exact iff_of_true rfl (.inl (by assumption))
    rename_i noWhite
    simp only [noWhite,false_or]
    split
    · exact iff_of_true rfl (.inl (by assumption))
    rename_i noOpen
    rw [or_iff_right noOpen]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by simp) (by assumption)
  · rename_i off
    exact iff_of_false (by simp) (fun h => off h.1)

theorem webSpace_discard {c : Config} {g : Goal} {src : Source} {x : Lexeme c g src}
    (yes : webSpace c g src = some x) :
    ∃ chunk rest step hit, x = .found chunk rest step (.isTrue hit) := by
  obtain ⟨s,_,rfl⟩ := Option.map_eq_some_iff.mp yes
  exact ⟨s.chunk,s.rest,s.step,s.trivia,rfl⟩

end Ecma262.Grammar.TriviaAudit
