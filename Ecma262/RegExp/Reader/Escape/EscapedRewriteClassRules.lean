module

public import Ecma262.RegExp.Reader.Escape.EscapedRewriteSelection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Literal grammar rejects raw line breaks even inside brackets. -/
def NoBreak (text : List Nat) := ∀ n ∈ text, n ∉ [10,13,8232,8233]

theorem NoBreak.append {xs ys : List Nat} :
    NoBreak (xs ++ ys) ↔ NoBreak xs ∧ NoBreak ys := List.forall_mem_append

theorem noBreak_of_good {s : State} {ns : List Nat} (visible : good s ns) : NoBreak ns := by
  induction ns generalizing s with
  | nil => simp [NoBreak]
  | cons n ns ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp visible
    intro m mem
    rcases List.mem_cons.mp mem with rfl|mem
    · simpa using (Bool.and_eq_true_iff.mp a).1
    exact ih b _ mem

namespace Classes

/-- For ordinary class atoms the literal parser is always inside the
brackets. In /v the literal parser may have exited a lexical class at
an earlier nested close bracket. Both states must then be considered. -/
inductive RuleKind where
  | bracket | ordinary | ranges | sets | escape | neutral | other

def kind : NT → RuleKind
  | .CharacterClass => .bracket
  | .ClassAtom | .ClassAtomNoDash => .ordinary
  | .ClassContents | .NonemptyClassRanges | .NonemptyClassRangesNoDash => .ranges
  | .ClassSetExpression | .ClassUnion | .ClassIntersection | .ClassSubtraction
  | .ClassSetRange | .ClassSetOperand | .NestedClass | .ClassStringDisjunction
  | .ClassStringDisjunctionContents | .ClassString | .NonEmptyClassString
  | .ClassSetCharacter => .sets
  | .ClassEscape | .CharacterEscape | .SyntaxCharacter | .IdentityEscape
  | .ClassSetReservedPunctuator | .SourceCharacter | .RegExpUnicodeEscapeSequence
  | .HexEscapeSequence | .ControlEscape | .CharacterClassEscape => .escape
  | .HexLeadSurrogate | .HexTrailSurrogate | .HexNonSurrogate | .Hex4Digits | .CodePoint
  | .HexDigits | .HexDigit | .DecimalDigit | .NumericLiteralSeparator | .AsciiLetter
  | .UnicodePropertyValueExpression | .UnicodePropertyName | .UnicodePropertyNameCharacters
  | .UnicodePropertyValue | .LoneUnicodePropertyNameOrValue | .UnicodePropertyValueCharacters
  | .UnicodePropertyNameCharacter | .UnicodePropertyValueCharacter => .neutral
  | _ => .other

def targets : RuleKind → State → List State
  | .bracket,.outside | .escape,.escaped | .neutral,.outside => [.outside]
  | .ordinary,.inside | .escape,.classEscaped | .neutral,.inside => [.inside]
  | .ranges,.inside | .sets,.inside | .sets,.outside => [.inside,.outside]
  | _,_ => []

def follows (out : List State) : List Atom → State → Bool
  | [],s => out.contains s
  | .look .. :: rest,s => follows out rest s
  | .chars text :: rest,s => good s text && follows out rest (walk s text)
  | .char .any :: rest,s => !(targets .escape s).isEmpty &&
      (targets .escape s).all (follows out rest)
  | .call nt _ :: rest,s => !(targets (kind nt) s).isEmpty &&
      (targets (kind nt) s).all (follows out rest)
  | .opt (.call nt _) :: rest,s => follows out rest s && !(targets (kind nt) s).isEmpty &&
      (targets (kind nt) s).all (follows out rest)
  | _,_ => false

def correct (nt : NT) (s : State) (r : Rule) :=
  (targets (kind nt) s).isEmpty || guardCase nt r || follows (targets (kind nt) s) r.rhs s

variable {nt : NT} {c : Config} {s : State} {r : Rule} {ρ : Env} {ts rest : Grammar.Stream}

theorem table (known : kind nt ≠ .other) (s : State) :
    (productions {} nt).all (correct nt s) = true := by
  unfold kind at known
  split at known <;> try contradiction
  all_goals cases s <;> rfl


def Meets (out : List State) (s : State) (text : List Nat) :=
  good s text = true ∧ walk s text ∈ out

private theorem allowed_ne {p : Nat} (h : p ∉ [10,13,8232,8233]) (no : p ≠ 47) :
    allowed s p = true := by simp [allowed,h,no]

private theorem any_source {p : CodePoint} (ok : NoBreak [p.val])
    (has : targets .escape s ≠ []) : Meets (targets .escape s) s [p.val] := by
  have h := ok p.val (.head _)
  cases s <;> first | contradiction |
    exact ⟨by simp [good,allowed,h], .head _⟩

private theorem point (d : Chart.D c ρ [.call .SourceCharacter []] ts rest) :
    ∃ p : CodePoint, spelling (d.forest.flatMap Node.span) = [p.val] := by
  cases d with
  | call mem _ sub _ next =>
    cases next
    change _ ∈ rulesSourceCharacter at mem
    cases List.mem_singleton.mp mem
    obtain ⟨p,eq⟩ := Inverse.source sub
    have span := List.append_cancel_right sub.forest_span
    rw [eq,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span] at span
    simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
    rw [← span,AnnexAudit.Priority.spelled]
    exact ⟨p,rfl⟩

private theorem guarded (mem : r ∈ productions {} nt) (check : guardCase nt r)
    (d : Chart.D c ρ r.rhs ts rest)
    (yes : r.check.holds c (spelling (d.forest.flatMap Node.span)) = true)
    (has : targets (kind nt) s ≠ []) (clean : NoBreak (spelling (d.forest.flatMap Node.span))) :
    Meets (targets (kind nt) s) s (spelling (d.forest.flatMap Node.span)) := by
  have forms : nt = .ClassAtomNoDash ∨ nt = .ClassSetCharacter := by
    have h := (Bool.and_eq_true_iff.mp check).1
    unfold UnicodeDisplay.guarded at h
    split at h <;> first | contradiction | exact .inl rfl | exact .inr rfl | cases s <;> contradiction
  rcases forms with rfl|rfl
  · change _ ∈ rulesClassAtomNoDash at mem
    rcases List.mem_cons.mp mem with rfl|last
    case inr => cases List.mem_singleton.mp last; contradiction
    obtain ⟨p,e⟩ := point d
    rw [e] at yes clean ⊢
    change (![[92],[93],[45]].contains [p.val]) = true at yes
    simp at yes
    have h := clean _ (.head _)
    cases s <;> try contradiction
    refine ⟨by simp [good,allowed,h],?_⟩
    change advance .inside p.val ∈ [State.inside]
    simp [advance,yes]
  · change _ ∈ rulesClassSetCharacter at mem
    simp only [rulesClassSetCharacter,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> try contradiction
    cases d with
    | look _ next =>
      obtain ⟨p,e⟩ := point next
      rw [Derivation.forest,e] at yes clean ⊢
      change (!ClassSetSyntaxCharacter.contains [p.val]) = true at yes
      simp [ClassSetSyntaxCharacter] at yes
      have h := clean _ (.head _)
      refine ⟨Bool.and_eq_true_iff.mpr ⟨allowed_ne h (by grind),rfl⟩,?_⟩
      change advance s p.val ∈ targets .sets s
      cases s <;> first | contradiction | simp [targets,advance,yes]


private theorem admit (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c nt) (d : Chart.D c ρ r.rhs ts rest)
    (yes : r.check.holds c (spelling (d.forest.flatMap Node.span)) = true)
    (has : targets (kind nt) s ≠ []) (clean : NoBreak (spelling (d.forest.flatMap Node.span)))
    (ih : follows (targets (kind nt) s) r.rhs s →
      Meets (targets (kind nt) s) s (spelling (d.forest.flatMap Node.span))) :
    Meets (targets (kind nt) s) s (spelling (d.forest.flatMap Node.span)) := by
  have known : kind nt ≠ .other := by intro h;rw [h] at has;cases s <;> contradiction
  have tag : role nt ≠ .unknown := by
    unfold kind at known;split at known <;> first | contradiction | decide
  rw [main_rules main tag] at mem
  have h := List.all_eq_true.mp (table known s) r mem
  rw [correct,Bool.or_eq_true,Bool.or_eq_true] at h
  rcases h with (bad|g)|e
  · exact False.elim (has (List.isEmpty_iff.mp bad))
  · exact guarded mem g d yes has clean
  exact ih e

private theorem join {a b : List Nat} {out : List State} {body : List Atom} {ok : List State}
    (left : NoBreak a → Meets ok s a) (moves : ok.all (follows out body) = true)
    (right : ∀ t, follows out body t → NoBreak b → Meets out t b)
    (clean : NoBreak (a ++ b)) : Meets out s (a ++ b) := by
  obtain ⟨ca,cb⟩ := NoBreak.append.mp clean
  obtain ⟨goodL,after⟩ := left ca
  obtain ⟨goodR,e⟩ := right _ (List.all_eq_true.mp moves _ after) cb
  rw [Meets,good_append,UnicodeDisplay.append,goodL,goodR]
  exact ⟨rfl,e⟩

theorem sound (main : (c.annexB && !c.unicodePattern) = false)
    {body : List Atom} (d : Chart.D c ρ body ts rest) {out : List State}
    (approved : follows out body s) (clean : NoBreak (spelling (d.forest.flatMap Node.span))) :
    Meets out s (spelling (d.forest.flatMap Node.span)) := by
  induction d generalizing s out with
  | done => exact ⟨rfl,List.contains_iff_mem.mp approved⟩
  | noLT | word | token => contradiction
  | look _ _ ih => exact ih approved clean
  | @skip _ _ _ _ a _ ih =>
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp approved).1).1 clean
  | @take _ a _ _ _ _ ih =>
    cases a <;> try contradiction
    obtain ⟨pair,last⟩ := Bool.and_eq_true_iff.mp approved
    exact ih (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp pair).2,last⟩) clean
  | chars h next ih =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append] at clean ⊢
    obtain ⟨here,there⟩ := Bool.and_eq_true_iff.mp approved
    rw [← h,← AnnexAudit.Priority.spelled] at here there
    unfold spelling at here
    rw [Meets,good_append,UnicodeDisplay.append,here]
    exact ih there (NoBreak.append.mp clean).2
  | @char _ _ _ _ cls p _ _ ih =>
    cases cls <;> try contradiction
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append] at clean ⊢
    obtain ⟨has,after⟩ := Bool.and_eq_true_iff.mp approved
    apply join (ok := targets .escape s) (fun h => any_source (p := p) h
      (by intro h; rw [h] at has; contradiction)) after _ clean
    exact fun _ => ih
  | call mem _ sub guard tail first second =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append] at clean ⊢
    obtain ⟨has,after⟩ := Bool.and_eq_true_iff.mp approved
    have same := List.append_cancel_right sub.forest_span
    rw [← same] at guard clean ⊢
    exact join (fun h => admit main mem sub guard (by intro e; rw [e] at has;contradiction) h
      (fun yes => first yes h)) after (fun _ => second) clean

end Classes

end Ecma262.RegExp.Reader.EscapedRewrite
