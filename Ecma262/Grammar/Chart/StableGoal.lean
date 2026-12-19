module

public import Ecma262.Grammar.Chart.Prefix.Substitution
public import Ecma262.Grammar.ASI.Operands
public import Ecma262.Grammar.Chart.GoalSelection
public import Ecma262.Grammar.Chart.Contextual.Types
public import Ecma262.Grammar.LexicalAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.StableGoal
open ASI

/-- The pending input element can only distinguish non-initial lexical
goals if it begins with a slash or right brace. -/
def stable (src : Source) : Bool := src.head? != some 47 && src.head? != some 125

/-- The two context bits exist even when we do not compute them. This
lemma is proof-only. It never determines which input element is read. -/
theorem context (c : Config) (goal : NT) (args : List Argument) (before : Stream) (first : Bool) :
    ∃ r t, lexicalContext c goal args before first r t := by
  classical
  exact ⟨decide (permits c goal args before .RegularExpressionLiteral),
    decide (permits c goal args before .TemplateMiddle ∨ permits c goal args before .TemplateTail),
    .inr ⟨decide_eq_true_iff,decide_eq_true_iff⟩⟩

structure Found (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) (src : Source) where
  chunk : Source
  rest : Source
  skip : Decidable (trivia c src rest)
  valid : ∃ r t, lexicalContext c goal args before first r t ∧
    Longest c (chooseGoal first r t) src chunk rest

/-- Retain the exact scan certificate without materializing every context
bit. The original stream, the augmented stream and the mask are data. -/
structure Result (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) (pending src : Source) where
  original : Stream
  tokens : Stream
  marks : List Bool
  lexed : ∃ contexts, Lexed c goal args before first pending contexts src original marks
  aligned : Augmented original tokens marks

variable {c : Config} {goal : NT} {args : List Argument}
  {before : Stream} {first r t r' t' : Bool} {pending src chunk rest : Source}

namespace Result

def eof (inserted : Bool) : Result c goal args before first pending [] :=
  if inserted then ⟨[],[semi],[true],⟨[],.eof (.inr rfl)⟩,.eof⟩
  else ⟨[],[],[],⟨[],.eof (.inl rfl)⟩,.finish⟩

def discard (valid : ∃ r t, lexicalContext c goal args before first r t ∧
      Longest c (chooseGoal first r t) src chunk rest)
    (skip : trivia c src rest)
    (after : Result c goal args before false (pending ++ chunk) rest) :
    Result c goal args before first pending src :=
  ⟨after.original,after.tokens,after.marks,by
    obtain ⟨_,_,ctx,step⟩ := valid
    obtain ⟨_,lexed⟩ := after.lexed
    exact ⟨_,.discard ctx step skip lexed⟩,after.aligned⟩

def emit (inserted : Bool)
    (valid : ∃ r t, lexicalContext c goal args (whenInserted inserted before) first r t ∧
      Longest c (chooseGoal first r t) src chunk rest)
    (probe : inserted = true → lookaheadAtInsertion c goal args before first pending src chunk)
    (keep : ¬ trivia c src rest)
    (after : Result c goal args
      (before ++ emitTokens inserted ⟨chunk,containsLT pending,pending⟩) false [] rest) :
    Result c goal args before first pending src :=
  let token : Token := ⟨chunk,containsLT pending,pending⟩
  ⟨token :: after.original,emitTokens inserted token ++ after.tokens,
    emitMask inserted ++ after.marks,by
      obtain ⟨_,_,ctx,step⟩ := valid
      obtain ⟨_,lexed⟩ := after.lexed
      exact ⟨_,.emit ctx probe step keep lexed⟩,.emit inserted token after.aligned⟩

theorem restore (result : Result c goal args before first pending src) :
    written result.marks result.tokens = result.original := result.aligned.restore

theorem count (result : Result c goal args before first pending src) :
    result.marks.length = result.tokens.length := result.aligned.count

def forget (full : ContextualFrom c goal args before first pending src) :
    Result c goal args before first pending src :=
  ⟨full.original,full.tokens,full.marks,⟨_,full.lexed⟩,full.aligned⟩

theorem represent (result : Result c goal args before first pending src) :
    ∃ full, forget full = result := by
  obtain ⟨gs,path⟩ := result.lexed
  exact ⟨⟨gs,result.original,result.tokens,result.marks,path,result.aligned⟩,rfl⟩

end Result


private def single (nt : NT) : Rule := ⟨[],[.call nt []],.always⟩

private def slash (r : Bool) : NT :=
  if r then .RegularExpressionLiteral else .DivPunctuator

private def brace (t : Bool) : NT :=
  if t then .TemplateSubstitutionTail else .RightBracePunctuator

private def common : List NT := [.WhiteSpace,.LineTerminator,.Comment,.CommonToken]

private theorem decomposition (c : Config) (r t : Bool) (rule : Rule) :
    rule ∈ productions c (chooseGoal false r t).nt ↔
      ∃ n, (n ∈ common ∨ n = slash r ∨ n = brace t) ∧ rule = single n := by
  have rhs : (∃ n, (n ∈ common ∨ n = slash r ∨ n = brace t) ∧ rule = single n) ↔
      rule = single .WhiteSpace ∨ rule = single .LineTerminator ∨ rule = single .Comment ∨
      rule = single .CommonToken ∨ rule = single (slash r) ∨ rule = single (brace t) := by
    simp [common,or_and_right,exists_or,or_assoc]
  rw [rhs]
  have exactOrder (a b : NT) :
      rule ∈ [single .WhiteSpace,single .LineTerminator,single .Comment,single .CommonToken,single a,single b] ↔
      rule = single .WhiteSpace ∨ rule = single .LineTerminator ∨ rule = single .Comment ∨
      rule = single .CommonToken ∨ rule = single a ∨ rule = single b := by simp
  cases r <;> cases t
  · exact exactOrder .DivPunctuator .RightBracePunctuator
  · exact exactOrder .DivPunctuator .TemplateSubstitutionTail
  · refine (exactOrder .RightBracePunctuator .RegularExpressionLiteral).trans ?_
    iterate 4 apply or_congr Iff.rfl
    exact or_comm
  · exact exactOrder .RegularExpressionLiteral .TemplateSubstitutionTail

private theorem alternatives :
    lexical c (chooseGoal false r t).nt src rest ↔
      ∃ n, (n ∈ common ∨ n = slash r ∨ n = brace t) ∧ lexical c n src rest := by
  constructor
  · rintro ⟨d⟩
    generalize eq : input src = ts at d
    cases d with
    | call member _ sub _ next =>
      cases next
      obtain ⟨n,choice,rfl⟩ := (decomposition _ _ _ _).mp member
      refine ⟨n,choice,?_⟩
      unfold lexical
      rw [eq]
      exact ⟨sub⟩
  · rintro ⟨n,choice,⟨d⟩⟩
    obtain ⟨part,eq⟩ := d.suffix
    unfold lexical
    rw [eq] at d ⊢
    exact ⟨Derivation.call ((decomposition _ _ _ _).mpr ⟨n,choice,rfl⟩)
      (by simp [single]) d rfl .done⟩

private theorem leading {n : Nat}
    (d : Derivation c (productions c) env (.chars (n :: ns) :: body) ts remaining)
    (start : ts = input src) (val : p.val = n) : src.head? = some (p : CodePoint) := by
  cases d with
  | @chars _ _ _ _ _ ps h _ =>
    cases ps with
    | nil => contradiction
    | cons x xs =>
      have eq : x = p := Fin.ext ((List.cons.inj h).1.trans val.symm)
      cases src with
      | nil => contradiction
      | cons y ys =>
        have same := (List.cons.inj start).1
        simp only [Token.mk.injEq,List.cons.injEq] at same
        exact congrArg some (same.1.1.symm.trans eq)

private theorem expand (lex : lexical c nt src rest) :
    ∃ rule ∈ productions c nt, Derives c (fun _ => false) rule.rhs (input src) (input rest) := by
  obtain ⟨d⟩ := lex
  generalize eq : input src = ts at d
  cases d with
  | call member _ sub _ next =>
    cases next
    exact ⟨_,member,⟨sub⟩⟩

private theorem slash_start (lex : lexical c (slash r) src rest) :
    src.head? = some 47 := by
  obtain ⟨rule,member,⟨d⟩⟩ := expand lex
  cases r with
  | false =>
    change rule ∈ rulesDivPunctuator at member
    simp only [rulesDivPunctuator,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> exact leading d rfl rfl
  | true =>
    change rule ∈ rulesRegularExpressionLiteral at member
    simp only [rulesRegularExpressionLiteral,List.mem_singleton] at member
    subst rule
    exact leading d rfl rfl

private theorem brace_start (lex : lexical c (brace t) src rest) :
    src.head? = some 125 := by
  obtain ⟨rule,member,⟨d⟩⟩ := expand lex
  cases t with
  | false =>
    change rule ∈ rulesRightBracePunctuator at member
    simp only [rulesRightBracePunctuator,List.mem_singleton] at member
    subst rule
    exact leading d rfl rfl
  | true =>
    change rule ∈ rulesTemplateSubstitutionTail at member
    simp only [rulesTemplateSubstitutionTail,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · obtain ⟨rule,member,⟨sub⟩⟩ := expand (nt := .TemplateMiddle) ⟨d⟩
      change rule ∈ rulesTemplateMiddle at member
      simp only [rulesTemplateMiddle,List.mem_singleton] at member
      subst rule
      exact leading sub rfl rfl
    · obtain ⟨rule,member,⟨sub⟩⟩ := expand (nt := .TemplateTail) ⟨d⟩
      change rule ∈ rulesTemplateTail at member
      simp only [rulesTemplateTail,List.mem_singleton] at member
      subst rule
      exact leading sub rfl rfl

/-- On slash the template bit is irrelevant. On right brace the regexp
bit is irrelevant. At every other position both bits are irrelevant. -/
theorem recognized (slashAgree : src.head? = some 47 → r = r')
    (braceAgree : src.head? = some 125 → t = t') (first : Bool) :
    lexical c (chooseGoal first r t).nt src rest ↔
    lexical c (chooseGoal first r' t').nt src rest := by
  cases first with
  | true => rfl
  | false =>
    rw [alternatives,alternatives]
    constructor
    · rintro ⟨n,common|rfl|rfl,matchN⟩
      · exact ⟨_,.inl common,matchN⟩
      · rw [← slashAgree (slash_start matchN)]
        exact ⟨_,.inr (.inl rfl),matchN⟩
      · rw [← braceAgree (brace_start matchN)]
        exact ⟨_,.inr (.inr rfl),matchN⟩
    · rintro ⟨n,common|rfl|rfl,matchN⟩
      · exact ⟨_,.inl common,matchN⟩
      · rw [slashAgree (slash_start matchN)]
        exact ⟨_,.inr (.inl rfl),matchN⟩
      · rw [braceAgree (brace_start matchN)]
        exact ⟨_,.inr (.inr rfl),matchN⟩

theorem transport (slashAgree : src.head? = some 47 → r = r')
    (braceAgree : src.head? = some 125 → t = t')
    (step : Longest c (chooseGoal first r t) src chunk rest) :
    Longest c (chooseGoal first r' t') src chunk rest :=
  ⟨step.parts,step.nonempty,(recognized slashAgree braceAgree _).mp step.recognized,
    fun _ other => step.maximal _ ((recognized slashAgree braceAgree _).mpr other),step.afterNumber⟩

theorem longest (ok : stable src = true)
    (step : Longest c (chooseGoal first r t) src chunk rest) (r' t' : Bool) :
    Longest c (chooseGoal first r' t') src chunk rest := by
  simp only [stable,Bool.and_eq_true,bne_iff_ne] at ok
  exact transport (fun h => (ok.1 h).elim) (fun h => (ok.2 h).elim) step

theorem changed (a : Longest c (chooseGoal first r t) src old oldRest)
    (b : Longest c (chooseGoal first r' t') src chunk rest) (ne : old ≠ chunk) :
    LexicalAudit.boundary (old.map Fin.val) = true := by
  have notStable : stable src ≠ true := fun ok => ne ((longest ok a r' t').unique b).1
  rw [a.parts] at notStable
  cases old with
  | nil => exact (a.nonempty rfl).elim
  | cons p ps =>
    simp [stable] at notStable
    by_cases h : p = 47
    · subst p; rfl
    · have eq := notStable h
      subst p
      rfl


/-- A selected goal only has to agree with the true context on this
source. The equivalence applies to every span, including rejections. -/
structure Selection (c : Config) (goal : NT) (args : List Argument)
    (before : Stream) (first : Bool) (src : Source) where
  g : Goal
  sound : ∃ r t, lexicalContext c goal args before first r t ∧
    ∀ chunk rest, Longest c g src chunk rest ↔ Longest c (chooseGoal first r t) src chunk rest

abbrev Oracle (c : Config) (goal : NT) (args : List Argument) (ε : Type) :=
  (before : Stream) → (first : Bool) → (src : Source) →
    Except ε (Selection c goal args before first src)

theorem Selection.valid (s : Selection c goal args before first src)
    (step : Longest c s.g src chunk rest) :
    ∃ r t, lexicalContext c goal args before first r t ∧
      Longest c (chooseGoal first r t) src chunk rest := by
  obtain ⟨r,t,ctx,eq⟩ := s.sound
  exact ⟨r,t,ctx,(eq _ _).mp step⟩

theorem Selection.reject (s : Selection c goal args before first src)
    (no : ∀ chunk rest, ¬Longest c s.g src chunk rest)
    (ctx : lexicalContext c goal args before first r t) :
    ∀ chunk rest, ¬Longest c (chooseGoal first r t) src chunk rest := by
  obtain ⟨_,_,ctx',eq⟩ := s.sound
  rw [ctx.unique ctx']
  exact fun _ _ hit => no _ _ ((eq _ _).mpr hit)

/-- Any certified selection, including one made without prefix queries,
has the same set of lexical endpoints as a successful oracle selection. -/
theorem Selection.equivalent (a b : Selection c goal args before first src) (chunk rest : Source) :
    Longest c a.g src chunk rest ↔ Longest c b.g src chunk rest := by
  obtain ⟨_,_,x,l⟩ := a.sound
  obtain ⟨_,_,y,r⟩ := b.sound
  rw [l chunk rest,r chunk rest,x.unique y]

def ofOracle {ε : Type} (oracle : ContextOracle c goal args ε) : Oracle c goal args ε :=
  fun before first _ => do
    let ctx ← oracle before first
    return ⟨chooseGoal first ctx.val.1 ctx.val.2,ctx.val.1,ctx.val.2,ctx.property,fun _ _ => Iff.rfl⟩

end Ecma262.Grammar.Chart.StableGoal

namespace Ecma262.Grammar.Chart
open ASI GoalSelection

namespace StableGoal

theorem agree (slashAgree : src.head? = some 47 → r = r')
    (braceAgree : src.head? = some 125 → t = t') :
    Longest c (chooseGoal first r t) src chunk rest ↔
      Longest c (chooseGoal first r' t') src chunk rest :=
  ⟨transport slashAgree braceAgree,transport (fun h => (slashAgree h).symm)
    (fun h => (braceAgree h).symm)⟩

/-- Cover an arbitrary source position by establishing only the context
facts that can affect its set of lexical endpoints. -/
def partialGoal (r t : Bool)
    (slashOK : src.head? = some 47 → (r = true ↔ permits c goal args before .RegularExpressionLiteral))
    (braceOK : src.head? = some 125 → (t = true ↔ permits c goal args before .TemplateMiddle ∨
      permits c goal args before .TemplateTail)) : Selection c goal args before first src :=
  ⟨chooseGoal first r t,by
    obtain ⟨actualR,actualT,ctx⟩ := context c goal args before first
    refine ⟨_,_,ctx,fun chunk rest => ?_⟩
    rcases ctx with initial|⟨regexp,template⟩
    · subst first; exact Iff.rfl
    · exact agree (fun h => Bool.eq_iff_iff.mpr ((slashOK h).trans regexp.symm))
        (fun h => Bool.eq_iff_iff.mpr ((braceOK h).trans template.symm))⟩

open TemplateContext

private theorem finalBrace (d : Derivation c (productions c) env [.chars [36,123]] ts []) :
    ts.getLast? = some ⟨[123],false,[]⟩ := by
  cases d with
  | @chars _ _ _ _ _ points h next =>
    cases next
    have eq : points = [36,123] := (List.map_inj_right (fun _ _ => Fin.ext)).mp h
    subst points
    rfl

theorem endsBrace (d : Derivation c (productions c) env [.call .TemplateHead args] (input ps) []) :
    ps.getLast? = some 123 := by
  have convert : (input ps).getLast? = some ⟨[123],false,[]⟩ := by
    generalize e : input ps = src at d ⊢
    cases d with
    | call mem _ body _ next =>
      cases next
      change _ ∈ rulesTemplateHead at mem
      obtain rfl := List.mem_singleton.mp mem
      generalize f : _ ++ [] = part at body ⊢
      cases body with
      | chars _ after =>
        cases after with
        | skip close =>
          rw [List.getLast?_append,finalBrace close]; rfl
        | take sub =>
          cases sub with
          | call _ _ _ _ close =>
            rw [List.getLast?_append,List.getLast?_append,finalBrace close]; rfl
  simp only [input,List.getLast?_map] at convert
  cases eq : ps.getLast? <;> simp [eq] at convert ⊢
  exact convert

/-- Both delimiters are necessary. A no-substitution template starts
with a backtick but also ends with one, so cannot open a substitution. -/
def possibleHead (t : Token) := t.text.head? == some 96 && t.text.getLast? == some 123

theorem clean_absent (old : TemplateContext.clean before) :
    (!before.any possibleHead) = true := by
  simp only [Bool.not_eq_true',List.any_eq_false,possibleHead]
  intro t mem
  have head := List.all_eq_true.mp old t mem
  simp only [bne_iff_ne] at head
  simp [head]

private theorem emitted (past : Derives c env [a] (part ++ suffix) suffix)
    (opens : opensTemplate a = true) : part.any possibleHead = true := by
  cases a <;> try contradiction
  simp [opensTemplate] at opens
  subst_vars
  obtain ⟨d⟩ := past
  generalize e : part ++ suffix = src at d
  cases d with
  | token sub next =>
    cases next
    rename_i t
    have eq : part = [t] := List.append_cancel_right (show part ++ suffix = [t] ++ suffix from e)
    simp [eq,possibleHead,starts sub,endsBrace sub]

private theorem opened (path : Reaches c t rest env parent body before role gap kind)
    (out : exterior body) (hit : continuation kind) : before.any possibleHead = true := by
  induction path with
  | word => simp [continuation] at hit
  | token =>
    have a := (Bool.and_eq_true_iff.mp out).1
    simp [continuation] at hit
    simp [exteriorAtom] at a
    exact False.elim (hit.elim a.1 a.2)
  | prior past _ ih =>
    rw [List.any_append,Bool.or_eq_true]
    exact (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp out).2).imp (emitted past) (fun e => ih e hit)
  | take _ ih =>
    have a := (Bool.and_eq_true_iff.mp out).1
    simp only [exteriorAtom] at a
    exact ih (by simp [exterior,a]) hit
  | call rule _ _ _ ih =>
    exact ih (exterior_sub rule (Bool.and_eq_true_iff.mp out).1) hit
  | restricted _ ih =>
    have b := (Bool.and_eq_true_iff.mp out).2
    simp only [opensTemplate,Bool.false_or,exterior,Bool.and_eq_true] at b
    exact ih (by simp [exterior,b.1]) hit

theorem opening_required (ext : exteriorNT goal)
    (hit : permits c goal args before .TemplateMiddle ∨ permits c goal args before .TemplateTail) :
    before.any possibleHead = true := by
  rcases hit with (⟨t,role,gap,path⟩|⟨t,role,gap,path⟩)
  · exact opened path (by simpa [exterior,exteriorAtom,opensTemplate] using ext) (.inl rfl)
  · exact opened path (by simpa [exterior,exteriorAtom,opensTemplate] using ext) (.inr rfl)

end StableGoal

/-- The initial goal and ordinary source positions need no prefix
queries. A slash after a certified operand or closing delimiter
uses a division goal.
For a right brace, first check for any possible template head, then
rule out prefixes with no outstanding substitution. Only the
remaining cases need probes. A skipped probe cannot
exhaust the search budget. All probes still made use the caller's
original oracle, including its handling of exhaustion. -/
def selectAt {ε : Type} {c : Config} {goal : NT} {args : List Argument}
    (syn : LexicalAudit.syntactic goal = true) (before : Stream) (first : Bool) (src : Source)
    (ask : Ask ε c goal args before) :
    Except ε (StableGoal.Selection c goal args before first src) := do
  if initial : first then
    return ⟨.initial,false,false,.inl initial,by subst first; exact fun _ _ => Iff.rfl⟩
  if slash : src.head? = some 47 then
    if prev : ASI.Operands.divisionBefore before then
      return StableGoal.partialGoal false false
        (fun _ => iff_of_false (by decide) (ASI.Operands.division_before syn prev))
        (by intro h; rw [slash] at h; contradiction)
    let re ← permitted syn ask .RegularExpressionLiteral (.inl rfl)
    return StableGoal.partialGoal (@decide _ re) false (fun _ => decide_eq_true_iff)
      (by intro h; rw [slash] at h; contradiction)
  else if brace : src.head? = some 125 then
    if outside : TemplateContext.exteriorNT goal && !before.any StableGoal.possibleHead then
      have info := Bool.and_eq_true_iff.mp outside
      return StableGoal.partialGoal false false (fun h => (slash h).elim)
        (fun _ => iff_of_false (by decide) fun hit => by
          have denial := info.2
          rw [StableGoal.opening_required info.1 hit] at denial
          contradiction)
    if outside : TemplateContext.exteriorNT goal && decide (Prefix.Substitution.depth before ≤ 0) then
      have info := Bool.and_eq_true_iff.mp outside
      return StableGoal.partialGoal false false (fun h => (slash h).elim)
        (fun _ => iff_of_false (by decide) fun hit =>
          Int.not_lt.mpr (of_decide_eq_true info.2) (Prefix.Substitution.positive syn info.1 hit))
    let tt ← either (permitted syn ask .TemplateMiddle (.inr (.inl rfl)))
      fun _ => permitted syn ask .TemplateTail (.inr (.inr rfl))
    return StableGoal.partialGoal false (@decide _ tt) (fun h => (slash h).elim)
      (fun _ => decide_eq_true_iff)
  else
    return StableGoal.partialGoal false false (fun h => (slash h).elim) (fun h => (brace h).elim)

end Ecma262.Grammar.Chart
