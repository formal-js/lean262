module

public import Ecma262.Grammar.FormatControls.Exclusion
public import Ecma262.Grammar.ParseFailure.First

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Config} {g : Goal} {p : CodePoint} {src rest chunk : Source}

private def starts : List NT :=
  [.CommonToken,.IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart,
   .PrivateIdentifier,.Punctuator,.OtherPunctuator,.OptionalChainingPunctuator,
   .DivPunctuator,.RightBracePunctuator,.NumericLiteral,.DecimalLiteral,
   .NonDecimalIntegerLiteral,.DecimalBigIntegerLiteral,.LegacyOctalIntegerLiteral,
   .DecimalIntegerLiteral,.BinaryIntegerLiteral,.OctalIntegerLiteral,.HexIntegerLiteral,
   .NonOctalDecimalIntegerLiteral,.DecimalDigit,.NonZeroDigit,
   .StringLiteral,.Template,.NoSubstitutionTemplate,.TemplateHead,.TemplateSubstitutionTail,
   .TemplateMiddle,.TemplateTail,.RegularExpressionLiteral]

private def blanks : Source :=
  [9,11,12,32,160,5760,8192,8193,8194,8195,8196,8197,8198,8199,8200,8201,8202,
    8239,8287,12288,65279]

private def nonWhite : List NT :=
  [.LineTerminator,.LineTerminatorSequence,.Comment,.HashbangComment,
    .MultiLineComment,.SingleLineComment,.SingleLineHTMLOpenComment,
    .SingleLineHTMLCloseComment,.SingleLineDelimitedComment] ++ starts

private theorem web : blanks.all (ParseFailure.Closed {annexB := true} nonWhite) = true := by
  decide +kernel

private theorem standard : blanks.all (ParseFailure.Closed {} nonWhite) = true := by
  decide +kernel

private theorem nonWhite_closed (c : Config) (w : White p) :
    ParseFailure.Closed c nonWhite p = true := by
  have eq : whitePoints = blanks.map Fin.val := rfl
  have mem := (white_iff p).mp w
  rw [eq,List.mem_map] at mem
  obtain ⟨q,m,h⟩ := mem
  have same : q = p := Fin.ext h
  subst q
  have valid : blanks.all (ParseFailure.Closed c nonWhite) = true := by
    rcases c with ⟨a,b,_⟩
    cases a <;> cases b
    all_goals first | exact standard | exact web
  exact List.all_eq_true.mp valid _ m

private def alternatives : List NT :=
  [.WhiteSpace,.LineTerminator,.Comment,.HashbangComment,.HTMLCloseComment,
    .CommonToken,.RegularExpressionLiteral,.DivPunctuator,.RightBracePunctuator,
    .TemplateSubstitutionTail]

private def common : List NT :=
  [.IdentifierName,.PrivateIdentifier,.Punctuator,.NumericLiteral,.StringLiteral,.Template]

private def singleRule (choices : List NT) (rule : Rule) : Bool :=
  match rule.rhs with
  | [.call n []] => choices.contains n
  | _ => false

private theorem alternatives_all (c : Config) (g : Goal) :
    (productions c g.nt).all (singleRule alternatives) = true := by
  cases g <;> try rfl
  change (if c.annexB && !c.moduleGoal then rulesInputElementHashbangOrRegExp_B
    else rulesInputElementHashbangOrRegExp).all _ = true
  split <;> rfl

private theorem choose {choices : List NT} {n : NT}
    (all : (productions c n).all (singleRule choices) = true) (lex : lexical c n src rest) :
    ∃ child ∈ choices, lexical c child src rest := by
  obtain ⟨d⟩ := lex
  generalize eq : input src = ts at d
  cases d with
  | @call _ rule _ _ _ _ _ _ member _ sub _ next =>
    cases next
    have good := List.all_eq_true.mp all _ member
    unfold singleRule at good
    split at good
    · rename_i child shape
      rw [shape] at sub
      exact ⟨child,List.contains_iff_mem.mp good,by unfold lexical; rw [eq]; exact ⟨sub⟩⟩
    · contradiction

/-- Every lexical goal admits whitespace as a separate input element.
This is a grammar alternative; an Annex B comment starting there can
consume a longer prefix. -/
theorem white_alternative (c : Config) (g : Goal) (w : White p) (tail : Source) :
    lexical c g.nt (p :: tail) tail := by
  have mem : ⟨[],[.call .WhiteSpace []],.always⟩ ∈ productions c g.nt := by
    cases g <;> try exact .head _
    change _ ∈ (if c.annexB && !c.moduleGoal then rulesInputElementHashbangOrRegExp_B
      else rulesInputElementHashbangOrRegExp)
    split <;> exact .head _
  obtain ⟨d⟩ := (white_lexical c p tail tail).mpr ⟨w,rfl⟩
  exact ⟨Derivation.call (part := input [p]) (ts := input tail) mem (by simp) d rfl .done⟩

/-- At a lexical boundary, a WhiteSpace character can only begin trivia,
even for a longer match such as Annex B's HTMLCloseComment. -/
theorem white_trivia (w : White p) (lex : lexical c g.nt (p :: tail) rest) :
    trivia c (p :: tail) rest := by
  obtain ⟨child,member,hit⟩ := choose (alternatives_all c g) lex
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl hit
  · exact .inr (.inl hit)
  · exact .inr (.inr (.inl hit))
  · exact .inr (.inr (.inr (.inl hit)))
  · exact .inr (.inr (.inr (.inr hit)))
  all_goals exact False.elim (ParseFailure.Closed.noLexical (nonWhite_closed c w) (by decide) hit)

/-- A whitespace code point found *inside* a token forces one of the
literal productions. The exclusion applies to the entire spelling, not
just its first code point. -/
def Literal (c : Config) (src rest : Source) :=
  lexical c .StringLiteral src rest ∨ lexical c .Template src rest ∨
    lexical c .RegularExpressionLiteral src rest ∨ lexical c .TemplateSubstitutionTail src rest

theorem white_inside (w : White p) (step : Longest c g src chunk rest)
    (keep : ¬trivia c src rest) (mem : p ∈ chunk) : Literal c src rest := by
  obtain ⟨child,member,hit⟩ := choose (alternatives_all c g) step.recognized
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (keep (.inl hit))
  · exact False.elim (keep (.inr (.inl hit)))
  · exact False.elim (keep (.inr (.inr (.inl hit))))
  · exact False.elim (keep (.inr (.inr (.inr (.inl hit)))))
  · exact False.elim (keep (.inr (.inr (.inr (.inr hit)))))
  · obtain ⟨child,member,hit⟩ := choose (choices := common) (by rfl) hit
    simp only [common,List.mem_cons,List.not_mem_nil,or_false] at member
    rw [step.parts] at hit
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (white_excluded w (.inl rfl) hit mem)
    · exact False.elim (white_excluded w (.inr (.inl rfl)) hit mem)
    · exact False.elim (white_excluded w (.inr (.inr (.inr (.inl rfl)))) hit mem)
    · exact False.elim (white_excluded w (.inr (.inr (.inl rfl))) hit mem)
    · exact .inl (step.parts.symm ▸ hit)
    · exact .inr (.inl (step.parts.symm ▸ hit))
  · exact .inr (.inr (.inl hit))
  · rw [step.parts] at hit
    exact False.elim (white_excluded w (.inr (.inr (.inr (.inr (.inl rfl))))) hit mem)
  · rw [step.parts] at hit
    exact False.elim (white_excluded w (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) hit mem)
  · exact .inr (.inr (.inr hit))

/-- Outside the initial goal of Annex B scripts, the only possible
match starting at whitespace is that single character. In particular
this holds between tokens, even in web browsers. -/
theorem white_longest (c : Config) (g : Goal) (w : White p) (tail : Source)
    (ordinary : g = .initial → (c.annexB && !c.moduleGoal) = false) :
    Longest c g (p :: tail) [p] tail := by
  refine ⟨rfl,by simp,white_alternative c g w tail,?_,
    fun h => False.elim (ParseFailure.Closed.noLexical (nonWhite_closed c w) (by decide) h)⟩
  intro other matchOther
  have all : (productions c g.nt).all (singleRule (.WhiteSpace :: nonWhite)) = true := by
    cases g <;> try rfl
    change (if c.annexB && !c.moduleGoal then rulesInputElementHashbangOrRegExp_B
      else rulesInputElementHashbangOrRegExp).all _ = true
    rw [ordinary rfl]; rfl
  obtain ⟨child,member,hit⟩ := choose all matchOther
  rcases List.mem_cons.mp member with rfl|excl
  · rw [((white_lexical c p tail other).mp hit).2]
    exact Nat.le_refl _
  · exact False.elim (ParseFailure.Closed.noLexical (nonWhite_closed c w) excl hit)

theorem pending_line (pending : Source) (w : White p) :
    containsLT (pending ++ [p]) = containsLT pending := by
  have h := w.plain.no_line
  unfold containsLT at *
  rw [List.any_append,h,Bool.or_false]

/-- Any sequence of white space may be inserted at a noninitial
boundary. Its source text is retained on the next token, with no new
line terminators and no new syntactic tokens. -/
theorem scan_between {ws : Source} (white : ∀ p ∈ ws, White p)
    (after : Scan c false (pending ++ ws) gs tail tokens) :
    containsLT (pending ++ ws) = containsLT pending ∧
    ∀ r t, Scan c false pending (List.replicate ws.length (r,t) ++ gs) (ws ++ tail) tokens := by
  induction ws generalizing pending with
  | nil => simpa using after
  | cons p ps ih =>
    have w := white p (by simp)
    have sub := ih (pending := pending ++ [p]) (fun q h => white q (by simp [h]))
      (by simpa using after)
    constructor
    · have eq := sub.1.trans (pending_line pending w)
      simpa using eq
    intro r t
    rw [List.length_cons,List.replicate_succ,List.cons_append,List.cons_append]
    exact .discard (white_longest c (chooseGoal false r t) w _ (by
      cases r <;> cases t <;> simp [chooseGoal]))
      (.inl ((white_lexical c p _ _).mpr ⟨w,rfl⟩)) (sub.2 r t)

theorem white_final (c : Config) (g : Goal) (w : White p) :
    Longest c g [p] [p] [] :=
  ⟨rfl,by simp,white_alternative c g w [],fun _ _ => Nat.zero_le _,
    fun h => False.elim (ParseFailure.Closed.noLexical (nonWhite_closed c w) (by decide) h)⟩

theorem scan_final (c : Config) (first r t : Bool) (pending : Source) (w : White p) :
    Scan c first pending [(r,t)] [p] [] :=
  .discard (white_final c _ w) (white_trivia (g := chooseGoal first r t) w (white_alternative c _ w [])) .endOfInput

theorem scan_boundary (w : White p)
    (scan : Scan c first pending gs (p :: tail) tokens) :
    ∃ r t more chunk rest, gs = (r,t) :: more ∧
      Longest c (chooseGoal first r t) (p :: tail) chunk rest ∧
      trivia c (p :: tail) rest ∧ Scan c false (pending ++ chunk) more rest tokens := by
  cases scan with
  | discard step skip next => exact ⟨_,_,_,_,_,rfl,step,skip,next⟩
  | emit step keep _ => exact False.elim (keep (white_trivia w step.recognized))

/-- Automatic semicolon insertion cannot turn whitespace at a lexical
boundary into an emitted token, even when probing an insertion would
select a different lexical goal. -/
theorem asi_boundary (w : White p)
    (lex : ASI.Lexed c goal args before first pending gs (p :: tail) tokens marks) :
    ∃ r t more chunk rest, gs = (r,t) :: more ∧
      ASI.lexicalContext c goal args before first r t ∧
      Longest c (chooseGoal first r t) (p :: tail) chunk rest ∧
      trivia c (p :: tail) rest ∧
      ASI.Lexed c goal args before false (pending ++ chunk) more rest tokens marks := by
  cases lex with
  | discard ctx step skip next => exact ⟨_,_,_,_,_,rfl,ctx,step,skip,next⟩
  | emit _ _ step keep _ => exact False.elim (keep (white_trivia w step.recognized))

theorem format_inside (cf : IsFormat p) (step : Longest c g src chunk rest)
    (keep : ¬trivia c src rest) (mem : p ∈ chunk) :
    Literal c src rest ∨ ((p.val = 8204 ∨ p.val = 8205) ∧
      (lexical c .IdentifierName src rest ∨ lexical c .PrivateIdentifier src rest)) := by
  obtain ⟨child,member,hit⟩ := choose (alternatives_all c g) step.recognized
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (keep (.inl hit))
  · exact False.elim (keep (.inr (.inl hit)))
  · exact False.elim (keep (.inr (.inr (.inl hit))))
  · exact False.elim (keep (.inr (.inr (.inr (.inl hit)))))
  · exact False.elim (keep (.inr (.inr (.inr (.inr hit)))))
  · obtain ⟨child,member,hit⟩ := choose (choices := common) (by rfl) hit
    simp only [common,List.mem_cons,List.not_mem_nil,or_false] at member
    have lex : lexical c child (chunk ++ rest) rest := step.parts ▸ hit
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr ⟨only_join cf (.inl rfl) lex mem,.inl hit⟩
    · exact .inr ⟨only_join cf (.inr (.inl rfl)) lex mem,.inr hit⟩
    · exact False.elim (never_inside cf (.inl rfl) lex mem)
    · exact False.elim (never_inside cf (.inr (.inr (.inr (.inl rfl)))) lex mem)
    · exact .inl (.inl hit)
    · exact .inl (.inr (.inl hit))
  · exact .inl (.inr (.inr (.inl hit)))
  · rw [step.parts] at hit
    exact False.elim (never_inside cf (.inr (.inl rfl)) hit mem)
  · rw [step.parts] at hit
    exact False.elim (never_inside cf (.inr (.inr (.inl rfl))) hit mem)
  · exact .inl (.inr (.inr (.inr hit)))

end Ecma262.Grammar.FormatControls
