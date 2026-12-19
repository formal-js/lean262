module

public import Ecma262.Grammar.LexicalDeterminism.Literal
public import Ecma262.Runtime.Conformance

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement
open Grammar Grammar.LexicalDeterminism Grammar.LexicalAudit Grammar.Notation Conformance

/-- Observations unaffected by derivation choices inside lexical tokens. -/
def Reading (tree : Node) (value : Option (Source × Source)) : Prop :=
  ∃ literal ∈ regularExpressions tree, RegExp.literalText literal = value

def Observed (tree : Node) (body flags : Source) := Reading tree (some (body,flags))

theorem production_observed :
    Reading (.production nt ts env children) value ↔ ∃ x ∈ children, Reading x value := by
  unfold Reading regularExpressions
  rw [Node.fold,Supplemental.fold_children]
  change (∃ l ∈ (children.map regularExpressions).flatten, _) ↔ _
  constructor
  · rintro ⟨l,mem,eq⟩
    obtain ⟨_,m,h⟩ := List.mem_flatten.mp mem
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp m
    exact ⟨x,p,l,h,eq⟩
  · rintro ⟨x,p,l,h,eq⟩
    exact ⟨l,List.mem_flatten.mpr ⟨_,List.mem_map_of_mem p,h⟩,eq⟩

private theorem token_observed (ne : nt ≠ .RegularExpressionLiteral) :
    Reading (.token nt t xs) value ↔ ∃ x ∈ xs, Reading x value := by
  rw [←production_observed (nt := nt) (env := fun _ => false) (ts := [])]
  unfold Reading regularExpressions
  rw [Node.fold,Node.fold]
  split
  · rename_i eq; exact False.elim (ne (Node.token.inj eq).1)
  rfl

private theorem no_lexical_token (d : Derivation c (productions c) ρ body ts rest)
    (h : body.all (compatible false) = true) : ∀ x ∈ d.forest, ¬Reading x value := by
  induction d with
  | done => simp [Derivation.forest]
  | chars _ _ ih | char _ _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl|m
    · rintro ⟨l,m,_⟩; cases m
    exact ih (Bool.and_eq_true_iff.mp h).2 x m
  | word | token | noLT => simp [compatible] at h
  | look _ _ ih | skip _ ih => exact ih (Bool.and_eq_true_iff.mp h).2
  | take _ ih => exact ih h
  | call mem _ _ _ _ first second =>
    obtain ⟨symbol,restOK⟩ := Bool.and_eq_true_iff.mp h
    have ok := alphabet_rule mem
    simp only [compatible,beq_iff_eq] at symbol
    rw [←symbol] at ok
    intro x member
    rcases List.mem_cons.mp member with rfl|m
    · rw [production_observed]
      rintro ⟨y,my,hit⟩
      exact first ok y my hit
    exact second restOK x m

private theorem no_reading (syn : syntaxAtoms (.token nt args) = true)
    (d : Derivation c (productions c) ρ [.call nt args] (input t.text) [])
    (ne : nt ≠ .RegularExpressionLiteral) : ¬ Reading (.token nt t d.forest) v := by
  have code : [.call nt args].all (compatible false) = true := by
    simp only [syntaxAtoms,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at syn
    rcases syn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [token_observed ne]
  rintro ⟨y,m,hit⟩
  exact no_lexical_token d code y m hit

private theorem extracted (syn : syntaxAtoms (.token nt args) = true)
    (d : Derivation c (productions c) ρ [.call nt args] (input t.text) []) :
    ¬ Reading (.token nt t d.forest) none := by
  by_cases eq : nt = .RegularExpressionLiteral
  · subst nt
    rintro ⟨l,m,h⟩
    obtain ⟨b,f,read⟩ := literal_total t d
    rw [List.mem_singleton.mp m] at h
    cases (h.symm.trans read)
  exact no_reading syn d eq

private theorem token_iff (syn : syntaxAtoms (.token nt args) = true)
    (d : Derivation c (productions c) ρ [.call nt args] (input t.text) []) :
    Observed (.token nt t d.forest) b f ↔ Spells t b f := by
  by_cases eq : nt = .RegularExpressionLiteral
  · subst nt
    rw [←literal_iff t d]
    change (∃ l ∈ [Node.token .RegularExpressionLiteral t d.forest], _) ↔ _
    simp
  constructor
  · exact fun h => False.elim (no_reading syn d eq h)
  · exact fun h => False.elim (eq (token_kind syn d h))

/-- Production spans are the concatenations of their direct children's
spans. Syntactic leaves agree with the literal test on their one token.
Lexical children are internal to leaves and have character spans. -/
inductive Aligned : Node → Prop
  | terminal (word : ∀ b f, ¬Spells t b f) : Aligned (.terminal [t])
  | token (text : ∀ b f, Observed (.token nt t xs) b f ↔ Spells t b f)
      (extract : ¬ Reading (.token nt t xs) none) :
      Aligned (.token nt t xs)
  | production (span : xs.flatMap Node.span = ts) (each : ∀ x ∈ xs, Aligned x) :
      Aligned (.production nt ts env xs)

theorem Aligned.observed (ok : Aligned tree) (b f : Source) :
    Observed tree b f ↔ ∃ t ∈ tree.span, Spells t b f := by
  induction ok with
  | terminal word =>
    simp only [Node.span,List.mem_singleton,exists_eq_left,iff_false_intro (word b f)]
    rw [iff_false]
    rintro ⟨l,m,_⟩; cases m
  | token text _ => simp only [Node.span,List.mem_singleton,exists_eq_left,text]
  | production span _ ih =>
    rw [Observed,production_observed,Node.span,←span]
    constructor
    · rintro ⟨x,m,h⟩
      obtain ⟨t,p,hit⟩ := (ih x m).mp h
      exact ⟨t,List.mem_flatMap.mpr ⟨x,m,p⟩,hit⟩
    · rintro ⟨t,p,hit⟩
      obtain ⟨x,m,h⟩ := List.mem_flatMap.mp p
      exact ⟨x,m,(ih x m).mpr ⟨t,h,hit⟩⟩

theorem Aligned.extracted (ok : Aligned tree) : ¬ Reading tree none := by
  induction ok with
  | terminal => rintro ⟨l,m,_⟩; cases m
  | token _ extract => exact extract
  | production _ _ ih =>
    rw [production_observed]
    rintro ⟨x,m,h⟩
    exact ih x m h

private theorem aligned_forest (d : Derivation c (productions c) ρ body ts rest)
    (ok : body.all literalAtom = true) : ∀ x ∈ d.forest, Aligned x := by
  induction d with
  | done => simp [Derivation.forest]
  | word eq _ ih =>
    obtain ⟨word,more⟩ := Bool.and_eq_true_iff.mp ok
    intro x m
    rcases List.mem_cons.mp m with rfl|h
    · exact .terminal fun _ _ => word_excluded word eq
    exact ih more x h
  | chars | char => simp [literalAtom,syntaxAtoms] at ok
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2
  | take _ ih => exact ih ok
  | call mem _ sub _ _ first second =>
    obtain ⟨a,more⟩ := Bool.and_eq_true_iff.mp ok
    intro x member
    rcases List.mem_cons.mp member with rfl|m
    · exact .production (List.append_cancel_right sub.forest_span)
        (first (literal_rule (Bool.and_eq_true_iff.mp a).1 mem))
    exact second more x m
  | token sub _ _ second =>
    obtain ⟨a,more⟩ := Bool.and_eq_true_iff.mp ok
    intro x member
    rcases List.mem_cons.mp member with rfl|m
    · exact .token (fun _ _ => token_iff (Bool.and_eq_true_iff.mp a).1 sub)
        (extracted (Bool.and_eq_true_iff.mp a).1 sub)
    exact second more x m

theorem aligned_root (syn : syntactic goal = true) (p : Parse c goal args ts) : Aligned (root p) := by
  cases p with
  | call mem _ sub _ done =>
    cases done
    exact .production (by simpa using sub.forest_span)
      (aligned_forest sub (literal_rule syn mem))

end Ecma262.Runtime.SourceAgreement
