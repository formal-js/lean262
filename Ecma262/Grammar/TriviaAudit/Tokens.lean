module

public import Ecma262.Grammar.TriviaAudit.Scanner

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

private def family (strings : Bool) : List NT :=
  [.Punctuator,.OptionalChainingPunctuator,.OtherPunctuator,.DivPunctuator,.RightBracePunctuator,
   .NumericLiteral,.NumericLiteralSeparator,.DecimalBigIntegerLiteral,.NonDecimalIntegerLiteral,
   .BigIntLiteralSuffix,.DecimalLiteral,.DecimalIntegerLiteral,.DecimalDigits,.DecimalDigit,
   .NonZeroDigit,.ExponentPart,.ExponentIndicator,.SignedInteger,.BinaryIntegerLiteral,
   .BinaryDigits,.BinaryDigit,.OctalIntegerLiteral,.OctalDigits,.LegacyOctalIntegerLiteral,
   .NonOctalDecimalIntegerLiteral,.LegacyOctalLikeDecimalDigits,.OctalDigit,.NonOctalDigit,
   .HexIntegerLiteral,.HexDigits,.HexDigit,.Hex4Digits,.CodePoint,.UnicodeEscapeSequence,
   .UnicodeIDStart,.IdentifierStart,.IdentifierStartChar,.IdentifierName,.PrivateIdentifier,
   .IdentifierPart,.IdentifierPartChar,.UnicodeIDContinue,.RegularExpressionFlags,
   .RegularExpressionLiteral,.RegularExpressionBody,.RegularExpressionChars,
   .RegularExpressionFirstChar,.RegularExpressionChar,.RegularExpressionBackslashSequence,
   .RegularExpressionNonTerminator,.RegularExpressionClass,.RegularExpressionClassChars,
   .RegularExpressionClassChar] ++
  if strings then [.StringLiteral,.DoubleStringCharacters,.SingleStringCharacters,
    .DoubleStringCharacter,.SingleStringCharacter,.EscapeSequence,.CharacterEscapeSequence,
    .SingleEscapeCharacter,.NonEscapeCharacter,.LegacyOctalEscapeSequence,.NonZeroOctalDigit,
    .ZeroToThree,.FourToSeven,.NonOctalDecimalEscapeSequence,.HexEscapeSequence] else []

private def forbidden (strings : Bool) : List Nat :=
  if strings then [10,13] else [10,13,8232,8233]

private def permitted (strings : Bool) : Atom → Bool
  | .chars ns => ns.all (fun n => !(forbidden strings).contains n)
  | .char .idStart | .char .idContinue => true
  | .call k _ => (family strings).contains k || (strings && k == .LineContinuation)
  | .opt a => permitted strings a
  | .look .. | .noLT => true
  | _ => false

private def excludes (strings : Bool) (r : Rule) : Bool :=
  match r.rhs,r.check with
  | [.call .SourceCharacter []],.exclude words => (forbidden strings).all (fun n => words.contains [n])
  | _,_ => false

private theorem closed (c : Config) (strings : Bool) :
    (family strings).all (fun k => (productions c k).all
      (fun r => r.rhs.all (permitted strings) || excludes strings r)) = true := by
  cases strings <;> rfl

/-- A decomposition of the consumed stream. For strings, CR and LF
must be covered by an actual LineContinuation derivation at their
own position. For other tokens in the family even LS and PS are
excluded and no continuation is possible. -/
inductive Covered (c : Config) (strings : Bool) : Stream → Stream → Prop where
  | clean (free : ∀ n ∈ spelling part, n ∉ forbidden strings) :
      Covered c strings (part ++ out) out
  | continuation (yes : strings = true)
      (read : Derives c env [.call .LineContinuation args] start out) : Covered c strings start out
  | join : Covered c strings start mid → Covered c strings mid out → Covered c strings start out

variable {strings : Bool}

private theorem outside (mem : p.val ∈ forbidden strings) :
    Class.idStart.accepts p = false ∧ Class.idContinue.accepts p = false := by
  have h : Line p := by
    rw [line_iff]
    cases strings
    · exact mem
    · change p.val ∈ [10,13] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
      exact mem.imp id Or.inl
  simp only [Line,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

private theorem checked (h : excludes strings r = true)
    (sub : Derivation c (productions c) env r.rhs (part ++ rest') rest')
    (ok : r.check.holds c (spelling part)) :
    Covered c strings (part ++ rest') rest' := by
  unfold excludes at h
  split at h <;> try contradiction
  rename_i words shape cond
  rw [shape] at sub
  have same : ∃ p : CodePoint, spelling part = [p.val] := by
    generalize eq : part ++ rest' = ts at sub
    cases sub with | call row _ sub _ next =>
    cases next
    change _ ∈ rulesSourceCharacter at row
    rw [rulesSourceCharacter,List.mem_singleton] at row
    cases row
    have eq' := List.append_cancel_right eq
    rw [← eq'] at sub
    generalize k : part ++ rest' = ds at sub
    cases sub with | @char _ _ _ _ _ p _ next =>
    cases next
    have value : part = input [p] := List.append_cancel_right k
    exact ⟨p,by rw [value];rfl⟩
  obtain ⟨p,same⟩ := same
  rw [cond,same] at ok
  apply Covered.clean
  intro n member hit
  rw [same,List.mem_singleton] at member
  subst n
  have bad := List.all_eq_true.mp h _ hit
  exact Bool.noConfusion ((congrArg (!·) bad).symm.trans ok)

private theorem cover (d : Derivation c (productions c) env body ts out)
    (yes : body.all (permitted strings) = true) : Covered c strings ts out := by
  induction d with
  | done => exact .clean (part := []) (by simp [spelling])
  | @chars text _ _ _ _ ps h _ ih =>
    obtain ⟨allow,tail⟩ := Bool.and_eq_true_iff.mp yes
    refine .join (.clean (part := input ps) ?_) (ih tail)
    intro n mem
    rw [Notation.spelling_input,h] at mem
    exact fun bad => Bool.noConfusion ((congrArg (!·) (List.contains_iff_mem.mpr bad)).symm.trans
      (List.all_eq_true.mp (show text.all (fun n => !(forbidden strings).contains n) from allow) _ mem))
  | @char _ _ _ _ k p good _ ih =>
    obtain ⟨allow,tail⟩ := Bool.and_eq_true_iff.mp yes
    refine .join (.clean (part := input [p]) ?_) (ih tail)
    intro n mem hit
    change n ∈ [p.val] at mem
    rw [List.mem_singleton] at mem
    subst n
    have no := outside hit
    cases k <;> try contradiction
    · exact Bool.noConfusion (no.1.symm.trans good)
    · exact Bool.noConfusion (no.2.symm.trans good)
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (Bool.and_eq_true_iff.mp yes).2
  | take _ ih => exact ih yes
  | @call k r env args part ts _ _ row enabled sub ok _ first later =>
    obtain ⟨allow,tail⟩ := Bool.and_eq_true_iff.mp yes
    refine .join ?_ (later tail)
    rcases Bool.or_eq_true_iff.mp allow with mem|cont
    · have rows := List.all_eq_true.mp (closed c strings) _ (List.contains_iff_mem.mp mem)
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp rows _ row) with fit|excluded
      · exact first fit
      · exact checked excluded sub ok
    · obtain ⟨on,kind⟩ := Bool.and_eq_true_iff.mp cont
      cases beq_iff_eq.mp kind
      exact .continuation on (env := env) (args := args) ⟨.call row enabled sub ok .done⟩
  | token | word => contradiction

/-- A LineContinuation starts with reverse solidus and consumes one
complete LineTerminatorSequence, including both code points of CRLF. -/
theorem continuation : lexical c .LineContinuation src rest ↔
    ∃ mid, src = 92::mid ∧ lexical c .LineTerminatorSequence mid rest := by
  rw [singleton (body := [.chars [92],.call .LineTerminatorSequence []]) rfl,seq]
  exact exists_congr fun _ => and_congr (fixed [92]) Iff.rfl

theorem string_covered (read : lexical c .StringLiteral src rest) :
    Covered c true (input src) (input rest) := by
  obtain ⟨d⟩ := read
  exact cover d rfl

private theorem no_line (covered : Covered c false ts out) :
    ∃ text, spelling ts = text ++ spelling out ∧ ∀ n ∈ text, n ∉ forbidden false := by
  induction covered with
  | clean free => exact ⟨_,List.flatMap_append,free⟩
  | continuation on => contradiction
  | join _ _ left right =>
    obtain ⟨xs,eq,free⟩ := left
    obtain ⟨ys,next,good⟩ := right
    exact ⟨xs ++ ys,by rw [eq,next,List.append_assoc],
      fun n m => (List.mem_append.mp m).elim (free n) (good n)⟩

theorem excluded (kind : nt = .IdentifierName ∨ nt = .PrivateIdentifier ∨ nt = .Punctuator ∨
    nt = .NumericLiteral ∨ nt = .RegularExpressionLiteral ∨ nt = .RightBracePunctuator ∨
    nt = .DivPunctuator) (read : lexical c nt (chunk ++ rest) rest) :
    containsLT chunk = false := by
  obtain ⟨d⟩ := read
  have good : [Atom.call nt []].all (permitted false) = true := by
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨text,eq,ok⟩ := no_line (cover d good)
  rw [Notation.spelling_input,Notation.spelling_input,List.map_append] at eq
  rw [← List.append_cancel_right eq] at ok
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨q,m,lt⟩ := contains.mp yes
  exact ok _ (List.mem_map_of_mem m) (line_iff.mp lt)

/-- Of the input elements the lexer actually emits, only the three
specified literal forms may contain line terminators. A regular
expression literal cannot absorb one, even in a bracketed class or
after a backslash. -/
theorem line_inside (step : Longest c g src chunk rest) (keep : ¬trivia c src rest)
    (yes : containsLT chunk = true) :
    lexical c .StringLiteral src rest ∨ lexical c .Template src rest ∨
      lexical c .TemplateSubstitutionTail src rest := by
  have bad {j : NT} (kind : j = .IdentifierName ∨ j = .PrivateIdentifier ∨ j = .Punctuator ∨
      j = .NumericLiteral ∨ j = .RegularExpressionLiteral ∨ j = .RightBracePunctuator ∨
      j = .DivPunctuator) (read : lexical c j src rest) : False :=
    Bool.noConfusion ((excluded kind (step.parts ▸ read)).symm.trans yes)
  obtain ⟨j,m,h⟩ := child g step.recognized
  rw [goals,List.mem_append] at m
  rcases m with m|m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (keep (.inl h))
    · exact False.elim (keep (.inr (.inl h)))
    · exact False.elim (keep (.inr (.inr (.inl h))))
    · obtain ⟨j,m,sub⟩ := choose (choices := [.IdentifierName,.PrivateIdentifier,.Punctuator,
        .NumericLiteral,.StringLiteral,.Template]) rfl h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals try exact False.elim (bad (by decide) sub)
      · exact .inl sub
      · exact .inr (.inl sub)
    · exact False.elim (bad (by decide) h)
    · exact .inr (.inr h)
    · exact False.elim (bad (by decide) h)
    · exact False.elim (bad (by decide) h)
    · exact False.elim (keep (.inr (.inr (.inr (.inr h)))))
  · split at m <;> simp at m
    subst j
    exact False.elim (keep (.inr (.inr (.inr (.inl h)))))

end Ecma262.Grammar.TriviaAudit
