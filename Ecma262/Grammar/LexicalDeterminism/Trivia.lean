module

public import Ecma262.Grammar.Chart.StableGoal
public import Ecma262.Grammar.Notation.Terminals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI LexicalAudit

/-- Discarded input cannot start with a right brace. A discarded slash
must be part of the comment delimiter, even in the Annex B HTML rules. -/
private def safeText : List Nat → Bool
  | 47 :: q :: _ => q == 42 || q == 47
  | [] | [47] | 125 :: _ => false
  | _ => true

private theorem safe_append (h : safeText xs = true) (ys : List Nat) :
    safeText (xs ++ ys) = true := by
  rcases xs with _|⟨x,_|⟨q,xs⟩⟩
  · contradiction
  · by_cases eq : x = 47
    · subst x; contradiction
    · by_cases brace : x = 125
      · subst x;contradiction
      · cases ys <;> simp [safeText,eq,brace]
  · by_cases e : x = 47
    · subst x; exact h
    · by_cases b : x = 125
      · subst x; contradiction
      · simp [safeText,e,b]

private def safeNT : List NT :=
  [.WhiteSpace,.LineTerminator,.LineTerminatorSequence,.Comment,.HashbangComment,.HTMLCloseComment,
   .MultiLineComment,.SingleLineComment,.SingleLineHTMLOpenComment,.SingleLineHTMLCloseComment,
   .SingleLineDelimitedComment,.WhiteSpaceSequence,.SingleLineDelimitedCommentSequence]

private def safeFirst : List Atom → Bool
  | .call nt _ :: _ => safeNT.contains nt
  | .chars text :: _ => safeText text
  | .char k :: _ => !k.accepts 47 && !k.accepts 125
  | .opt (.call nt _) :: body => safeNT.contains nt && safeFirst body
  | _ => false

private theorem closed (c : Config) :
    safeNT.all (fun nt => (productions c nt).all fun r => safeFirst r.rhs) = true := by
  cases c with
  | mk annex moduleGoal _ _ _ _ => cases annex <;> cases moduleGoal <;> rfl

private theorem first_safe (d : Derivation c (productions c) env body ts rest)
    (ok : safeFirst body = true) : safeText (spelling (d.forest.flatMap Node.span)) = true := by
  induction d with
  | @chars text _ _ _ _ ps eq _ _ =>
    subst text
    simp only [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append]
    have h : safeText (spelling (input ps)) = true := by rw [Notation.spelling_input]; exact ok
    exact safe_append h _
  | @char _ _ _ _ k p yes _ _ =>
    have ne : p.val ≠ 47 := by
      intro e
      have eq : p = 47 := Fin.ext e
      simp [safeFirst,←eq,yes] at ok
    have br : p.val ≠ 125 := by
      intro e
      have eq : p = 125 := Fin.ext e
      simp [safeFirst,←eq,yes] at ok
    have h : safeText [p.val] = true := by simp [safeText,ne,br]
    exact safe_append h _
  | @call nt r env args part tail _ _ member _ sub _ next inner _ =>
    have all := List.all_eq_true.mp (closed c) nt (List.contains_iff_mem.mp ok)
    have h := inner (List.all_eq_true.mp all _ member)
    have span := List.append_cancel_right sub.forest_span
    rw [span] at h
    simp only [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append]
    exact safe_append h _
  | @take _ a _ _ _ _ ih =>
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp ok).1
  | @skip _ _ _ _ a _ ih =>
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp ok).2
  | done | word | token | noLT | look => contradiction

private theorem safe_trivia (h : trivia c src rest) (eq : src = chunk ++ rest) :
    safeText (chunk.map Fin.val) = true := by
  subst src
  have first (nt : NT) (member : nt ∈ safeNT) (lex : lexical c nt (chunk ++ rest) rest) :
      safeText (chunk.map Fin.val) = true := by
    obtain ⟨d⟩ := lex
    have ok := first_safe d (List.contains_iff_mem.mpr member)
    have span := d.forest_span.trans (show input (chunk ++ rest) = input chunk ++ input rest from List.map_append)
    rw [List.append_cancel_right span,Notation.spelling_input] at ok
    exact ok
  rcases h with x|x|x|x|x <;> exact first _ (by decide) x

theorem trivia_boundary (h : trivia c src rest) (eq : src = chunk ++ rest)
    (mark : boundary (chunk.map Fin.val) = true) :
    ∃ q tail, chunk = 47 :: q :: tail ∧ (q = 42 ∨ q = 47) := by
  have ok := safe_trivia h eq
  rcases chunk with _|⟨p,ps⟩
  · contradiction
  simp [boundary] at mark
  rcases mark with slash|brace
  · have same : p = 47 := Fin.ext slash
    subst p
    cases ps with
    | nil => contradiction
    | cons q qs =>
      refine ⟨q,qs,rfl,?_⟩
      change (q.val == 42 || q.val == 47) = true at ok
      simp only [Bool.or_eq_true,beq_iff_eq] at ok
      exact ok.imp Fin.ext Fin.ext
  · have same : p = 125 := Fin.ext brace
    subst p
    cases ps <;> contradiction

private def Begins (c : Config) (body : List Atom) (s : Source) :=
  ∃ rest, Derives c (fun _ => false) body (input s) rest

private theorem Begins.call (h : Begins c (.call nt [] :: body) s) :
    ∃ r ∈ productions c nt, ∃ part rest, input s = part ++ rest ∧
      r.check.holds c (spelling part) = true ∧
      Derives c (fun _ => false) r.rhs (input s) rest := by
  obtain ⟨_,d⟩ := h
  obtain ⟨_,x,_⟩ := (Chart.Body.cons_iff _).mp d
  obtain ⟨r,part,member,eq,_,e,chk⟩ := Notation.alternative_iff.mp x
  exact ⟨r,member,_,_,eq,chk,e⟩

private theorem Begins.chars (h : Begins c (.chars [n] :: body) (p :: s)) :
    p.val = n ∧ Begins c body s := by
  obtain ⟨_,d⟩ := h
  obtain ⟨_,x,more⟩ := (Chart.Body.cons_iff _).mp d
  obtain ⟨ps,eq,ns⟩ := Notation.chars_iff.mp x
  rcases ps with _|⟨q,_|⟨r,rs⟩⟩ <;> simp [input] at ns eq
  exact ⟨eq.1 ▸ ns,_,eq.2.symm ▸ more⟩

private theorem line_one (d : Derives c (fun _ => false) [.call .RegularExpressionNonTerminator []]
    (input (q :: s)) rest) : rest = input s := by
  obtain ⟨r,_,mem,_,_,sub,_⟩ := Notation.alternative_iff.mp d
  change r ∈ rulesRegularExpressionNonTerminator at mem
  rw [rulesRegularExpressionNonTerminator,List.mem_singleton] at mem
  subst r
  obtain ⟨r,_,mem,_,_,⟨sub⟩,_⟩ := Notation.alternative_iff.mp sub
  change r ∈ rulesSourceCharacter at mem
  rw [rulesSourceCharacter,List.mem_singleton] at mem
  subst r
  cases sub with | char _ next => cases next; rfl

theorem no_regexp (mark : q = 42 ∨ q = 47) :
    ¬ lexical c .RegularExpressionLiteral (47 :: q :: s) rest := by
  intro lex
  have start : Begins c [.call .RegularExpressionLiteral []] (47 :: q :: s) := ⟨_,lex⟩
  obtain ⟨r,mem,_,mid,_,_,sub⟩ := start.call
  change r ∈ rulesRegularExpressionLiteral at mem
  rw [rulesRegularExpressionLiteral,List.mem_singleton] at mem
  subst r
  obtain ⟨_,tail⟩ := Begins.chars ⟨mid,sub⟩
  obtain ⟨r,mem,_,mid,_,_,sub⟩ := tail.call
  change r ∈ rulesRegularExpressionBody at mem
  rw [rulesRegularExpressionBody,List.mem_singleton] at mem
  subst r
  obtain ⟨r,mem,part,rem,eq,check,sub⟩ := Begins.call ⟨mid,sub⟩
  change r ∈ rulesRegularExpressionFirstChar at mem
  simp only [rulesRegularExpressionFirstChar,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · have same := line_one sub
    subst rem
    have ident : part = input [q] := List.append_cancel_right eq.symm
    subst part
    rcases mark with rfl|rfl <;> contradiction
  · obtain ⟨r,mem,_,last,_,_,sub⟩ := Begins.call ⟨rem,sub⟩
    change r ∈ rulesRegularExpressionBackslashSequence at mem
    rw [rulesRegularExpressionBackslashSequence,List.mem_singleton] at mem
    subst r
    have eq := (Begins.chars ⟨last,sub⟩).1
    rcases mark with rfl|rfl <;> contradiction
  · obtain ⟨r,mem,_,last,_,_,sub⟩ := Begins.call ⟨rem,sub⟩
    change r ∈ rulesRegularExpressionClass at mem
    rw [rulesRegularExpressionClass,List.mem_singleton] at mem
    subst r
    have eq := (Begins.chars ⟨last,sub⟩).1
    rcases mark with rfl|rfl <;> contradiction

private theorem slash_rules (c : Config) (r : Bool) (rule : Rule) :
    rule ∈ productions c (chooseGoal false r false).nt ↔
      rule ∈ [⟨[],[.call .WhiteSpace []],.always⟩,
        ⟨[],[.call .LineTerminator []],.always⟩,⟨[],[.call .Comment []],.always⟩,
        ⟨[],[.call .CommonToken []],.always⟩,⟨[],[.call .RightBracePunctuator []],.always⟩] ∨
      rule = ⟨[],[.call (if r then .RegularExpressionLiteral else .DivPunctuator) []],.always⟩ := by
  cases r
  · change rule ∈ rulesInputElementDiv ↔ _
    simp only [rulesInputElementDiv,List.mem_cons,List.not_mem_nil,or_false,Bool.false_eq_true,ite_false]
    repeat' first | apply or_congr Iff.rfl | exact or_comm | rw [or_assoc]
  · change rule ∈ rulesInputElementRegExp ↔ _
    simp [rulesInputElementRegExp,or_assoc]

private theorem shared (mark : q = 42 ∨ q = 47)
    (lex : lexical c (chooseGoal false r t).nt (47 :: q :: s) rest) (r' t' : Bool) :
    lexical c (chooseGoal false r' t').nt (47 :: q :: s) rest ∨ rest = q :: s := by
  have ne : (47 :: q :: s).head? ≠ some (125 : CodePoint) := by change some (47 : CodePoint) ≠ some 125;decide
  have same (a b b') : lexical c (chooseGoal false a b).nt (47 :: q :: s) rest ↔
      lexical c (chooseGoal false a b').nt (47 :: q :: s) rest :=
    Chart.StableGoal.recognized (fun _ => rfl) (fun h => False.elim (ne h)) _
  rw [same r t false] at lex
  rw [same r' t' false]
  obtain ⟨row,part,mem,eq,guard,sub,checked⟩ := Notation.alternative_iff.mp lex
  rcases (slash_rules c r row).mp mem with common|special
  · exact .inl (Notation.alternative_iff.mpr
      ⟨row,part,(slash_rules c r' row).mpr (.inl common),eq,guard,sub,checked⟩)
  subst row
  cases r with
  | true => exact False.elim (no_regexp mark sub)
  | false =>
    obtain ⟨row,_,mem,_,_,sub,_⟩ := Notation.alternative_iff.mp sub
    change row ∈ rulesDivPunctuator at mem
    simp only [rulesDivPunctuator,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · obtain ⟨ps,eq,m⟩ := Notation.chars_input.mp sub
      rcases ps with _|⟨_,_|⟨_,_⟩⟩ <;> simp at m eq
      exact .inr eq.2.symm
    · obtain ⟨ps,eq,m⟩ := Notation.chars_input.mp sub
      rcases ps with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> simp at m eq
      have bad : q.val = 61 := by rw [eq.2.1];exact m.2
      rcases mark with rfl | rfl <;> contradiction

/-- Across all non-initial lexical goals, maximal munch must agree on
a discarded input element. In particular a comment delimiter cannot
become the start of a regexp, and a single slash cannot win a tie. -/
theorem trivia_agrees
    (a : Longest c (chooseGoal first r t) src x xs)
    (b : Longest c (chooseGoal first r' t') src y ys)
    (skip : trivia c src xs) : x = y ∧ xs = ys := by
  cases first with
  | true => exact a.unique b
  | false =>
    by_cases eq : x = y
    · subst y
      exact ⟨rfl,List.append_cancel_left (a.parts.symm.trans b.parts)⟩
    have bound := Chart.StableGoal.changed a b eq
    obtain ⟨q,tail,rfl,mark⟩ := trivia_boundary skip a.parts bound
    have parts := a.parts
    subst src
    have large : xs.length ≤ ys.length := by
      rcases shared mark b.recognized r t with common|small
      · exact a.maximal _ common
      · rw [small];simp;omega
    have small : ys.length ≤ xs.length := by
      rcases shared mark a.recognized r' t' with common|small
      · exact b.maximal _ common
      · have len := congrArg List.length small
        simp at len;omega
    have eqs : xs.length = ys.length := Nat.le_antisymm large small
    have parts := b.parts
    have len := congrArg List.length parts
    simp only [List.length_append,eqs] at len
    have eqLen := Nat.add_right_cancel len
    have same := congrArg (List.take y.length) parts
    rw [←eqLen,List.take_left,eqLen,List.take_left] at same
    exact False.elim (eq same)

end Ecma262.Grammar.LexicalDeterminism
