module

public import Ecma262.Grammar.LexicalAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Probes

open ASI LexicalAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- A lexical context asks only about these three token nonterminals. -/
abbrev Requested (nt : NT) : Prop :=
  nt = .RegularExpressionLiteral ∨ nt = .TemplateMiddle ∨ nt = .TemplateTail

def text : NT → Source
  | .RegularExpressionLiteral => [47,97,47]
  | .TemplateMiddle => [125,36,123]
  | .TemplateTail => [125,96]
  | _ => []

def sample (nt : NT) (line : Bool) : Token :=
  ⟨text nt,line,if line then [10] else []⟩

def samples (nt : NT) : List Token := [sample nt false,sample nt true]

theorem sample_boundary (kind : Requested nt) (line : Bool) :
    boundary ((sample nt line).text.map Fin.val) = true := by
  rcases kind with rfl|rfl|rfl <;> rfl

/-- Parse the three spellings using the actual lexical rules, under any
caller parameters and switches. The regexp has a nonempty body. -/
theorem sample_lex (kind : Requested nt) (line : Bool) (c : Config) (env : Env)
    (args : List Argument) :
    Derives c env [.call nt args] (input (sample nt line).text) [] := by
  rcases kind with rfl|rfl|rfl
  · refine ⟨Derivation.call (part := input [47,97,47]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done⟩
    refine .chars (ps := [47]) (ts := input [97,47]) rfl ?_
    refine Derivation.call (part := input [97]) (ts := input [47]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl ?_
    · refine Derivation.call (part := input [97]) (ts := input [47]) (r := ⟨[],_,_⟩)
        (.head _) (by simp) ?_ rfl ?_
      · refine Derivation.call (part := input [97]) (ts := input [47]) (r := ⟨[],_,_⟩)
          (.head _) (by simp) ?_ rfl .done
        exact Derivation.call (part := input [97]) (ts := input [47]) (r := ⟨[],_,_⟩)
          (.head _) (by simp) (.char (p := 97) rfl .done) rfl .done
      · exact Derivation.call (part := []) (ts := input [47]) (r := ⟨[],_,_⟩)
          (.head _) (by simp) .done rfl .done
    · refine .chars (ps := [47]) (ts := []) rfl ?_
      exact Derivation.call (part := []) (ts := []) (r := ⟨[],_,_⟩)
        (.head _) (by simp) .done rfl .done
  · exact ⟨Derivation.call (part := input [125,36,123]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [125]) (ts := input [36,123]) rfl
        (.skip (.chars (ps := [36,123]) (ts := []) rfl .done))) rfl .done⟩
  · exact ⟨Derivation.call (part := input [125,96]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [125]) (ts := input [96]) rfl
        (.skip (.chars (ps := [96]) (ts := []) rfl .done))) rfl .done⟩

/-- Strengthen the suffix-independence certificate to rule out boundary
spellings even at the final word position of every syntactic lookahead. -/
def blind : List Look → Bool
  | [] => true
  | .noLT :: rest => blind rest
  | .word choices :: rest => choices.all (fun w => !boundary w) && blind rest

def safe : Atom → Bool
  | .call nt _ => syntactic nt
  | .token .. | .word .. | .noLT => true
  | .look _ alts => alts.all blind
  | .opt a => safe a
  | .chars .. | .char .. => false

def certificate (c : Config) : Bool :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      (productions c (NT.ofNat i)).all fun r => r.rhs.all safe

theorem certified (c : Config) : certificate c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

theorem rule_safe (syn : syntactic nt = true) (member : r ∈ productions c nt) :
    r.rhs.all safe = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have checked := List.all_eq_true.mp (certified c) _ index
  rw [Ecma262.Grammar.NT.ofNat_ctorIdx] at checked
  exact List.all_eq_true.mp checked r member

structure Equivalent (t u : Token) : Prop where
  left : boundary (t.text.map Fin.val) = true
  right : boundary (u.text.map Fin.val) = true
  line : t.lineBefore = u.lineBefore

private theorem absent {text : List Nat} {words : List (List Nat)} (ok : words.all (fun w => !boundary w) = true)
    (special : boundary text = true) : words.contains text = false := by
  refine Bool.eq_false_iff.mpr ?_
  intro present
  have not := List.all_eq_true.mp ok _ (List.contains_iff_mem.mp present)
  simp [special] at not

theorem ahead_eq (ok : blind look = true) (eq : Equivalent t u)
    (before left right : Stream) :
    ahead look (before ++ t :: left) = ahead look (before ++ u :: right) := by
  induction look generalizing before with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | noLT =>
      have same : sameLine (before ++ t :: left) = sameLine (before ++ u :: right) := by
        cases before <;> simp [sameLine,eq.line]
      rw [ahead,ahead,same,ih ok]
    | word words =>
      obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp ok
      cases before with
      | cons x xs => simp only [List.cons_append,ahead,ih more]
      | nil =>
        simp only [List.nil_append,ahead,absent first eq.left,absent first eq.right,Bool.false_and]

/-- If a syntax derivation ends before a slash or right brace, substituting
a boundary token with the same line flag and an arbitrary suffix preserves
the match, including lookaheads inside nested productions. -/
theorem prior_derivation (d : Derivation c (productions c) env body ts rest)
    (syntaxOK : body.all safe = true)
    (sameToken : Equivalent t u)
    (right : Stream) (matched : ts = part ++ rest) (leftover : rest = before ++ t :: left) :
    Derives c env body (part ++ (before ++ u :: right)) (before ++ u :: right) := by
  induction d generalizing before part with
  | done =>
    have eq : part = [] := Ecma262.Grammar.LexicalAudit.suffixPart matched rfl
    subst part
    exact ⟨.done⟩
  | @word _ _ _ _ _ x text next ih =>
    obtain ⟨sub,tail⟩ := next.suffix
    have eq : part = x :: sub := Ecma262.Grammar.LexicalAudit.suffixPart matched (congrArg (x :: ·) tail)
    subst part
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 tail leftover
    exact ⟨.word text h⟩
  | @token _ _ _ _ _ _ x lex next _ ih =>
    obtain ⟨sub,tail⟩ := next.suffix
    have eq : part = x :: sub := Ecma262.Grammar.LexicalAudit.suffixPart matched (congrArg (x :: ·) tail)
    subst part
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 tail leftover
    exact ⟨.token lex h⟩
  | noLT same next ih =>
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 matched leftover
    refine ⟨.noLT ?_ h⟩
    rw [matched,leftover] at same
    cases part <;> cases before <;> first | exact same | simpa [sameLine,sameToken.line] using same
  | look test next ih =>
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp syntaxOK
    obtain ⟨h⟩ := ih more matched leftover
    refine ⟨.look ?_ h⟩
    rw [matched,leftover,← List.append_assoc] at test
    rw [← test,← List.append_assoc]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,List.any_eq_true]
    apply exists_congr
    intro a
    apply and_congr_right
    intro mem
    rw [ahead_eq (List.all_eq_true.mp ok a mem) sameToken _ left right]
  | skip next ih =>
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 matched leftover
    exact ⟨.skip h⟩
  | take next ih =>
    obtain ⟨h⟩ := ih syntaxOK matched leftover
    exact ⟨.take h⟩
  | @call nt rule env args chunk tail body rest member enabled sub check next inner later =>
    obtain ⟨front,eq⟩ := next.suffix
    have partEq : part = chunk ++ front :=
      Ecma262.Grammar.LexicalAudit.suffixPart matched (by rw [eq,List.append_assoc])
    subst part
    obtain ⟨syn,more⟩ := Bool.and_eq_true_iff.mp syntaxOK
    obtain ⟨h⟩ := later more eq leftover
    have htail : tail = (front ++ before) ++ t :: left := by
      rw [eq,leftover,List.append_assoc]
    obtain ⟨k⟩ := inner (rule_safe syn member)
      (part := chunk) rfl htail
    rw [List.append_assoc] at k
    rw [List.append_assoc]
    exact ⟨.call member enabled k check h⟩
  | chars | char => contradiction

/-- The only nontrivial syntax-level span check applies to a single
IdentifierName token. No probe can lie on that path. -/
private theorem identifier_only
    (d : Reaches c t rest env parent [.token .IdentifierName []] before role gap out) :
    out = some .IdentifierName := by
  cases d with
  | token => rfl
  | prior _ next => cases next

private theorem check_stable (kind : Requested nt) (syn : syntactic outer = true)
    (member : r ∈ productions c outer)
    (d : Reaches c t left env parent r.rhs before role gap (some nt)) :
    acceptsPrefix c env r before u right := by
  have check := (Bool.and_eq_true_iff.mp (syntax_rule syn member)).2
  unfold acceptsPrefix
  cases h : r.check <;> rw [h] at check <;> try contradiction
  · trivial
  · have shape := (Bool.and_eq_true_iff.mp check).2
    split at shape <;> try contradiction
    rename_i eq
    rw [eq] at d
    have impossible := identifier_only d
    rcases kind with rfl|rfl|rfl <;> contradiction

theorem replace (kind : Requested nt) (d : Reaches c t left env parent body before role gap output)
    (hit : output = some nt) (ok : body.all safe = true) (right : Stream) :
    Reaches c (sample nt t.lineBefore) right env parent body before role gap output := by
  have eq : Equivalent t (sample nt t.lineBefore) :=
    ⟨lexicalBoundary kind (hit ▸ d),sample_boundary kind _,rfl⟩
  induction d with
  | word => contradiction
  | token =>
    cases hit
    exact .token (sample_lex kind _ _ _ _)
  | prior matched _ ih =>
    obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨d⟩ := matched
    exact .prior (prior_derivation d (by simpa using first) eq right rfl rfl) (ih hit more)
  | take _ ih =>
    have first := (Bool.and_eq_true_iff.mp ok).1
    exact .take (ih hit (by simpa [safe] using first))
  | call member enabled _ sub ih =>
    have syn := (Bool.and_eq_true_iff.mp ok).1
    exact .call member enabled (check_stable kind syn member (hit ▸ sub))
      (ih hit (rule_safe syn member))
  | restricted _ ih =>
    have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
    exact .restricted (ih hit (by simpa using first))

/-- Every successful request can use the probe of the same kind with
the same line-break flag. The converse uses the probe itself as witness. -/
theorem permits_iff (syn : syntactic goal = true) (kind : Requested nt) :
    ASI.permits c goal args before nt ↔
      ∃ t ∈ samples nt, ∃ role gap, ASI.atToken c goal args before t [] role gap (some nt) := by
  constructor
  · rintro ⟨t,role,gap,d⟩
    refine ⟨sample nt t.lineBefore,?_,role,gap,replace kind d rfl (by simpa [safe] using syn) []⟩
    cases t.lineBefore <;> simp [samples]
  · rintro ⟨t,_,role,gap,d⟩
    exact ⟨t,role,gap,d⟩

end Ecma262.Grammar.Chart.Probes
