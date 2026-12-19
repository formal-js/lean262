module

public import Ecma262.Runtime.SourceAgreement.Localization.Width

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization
open Grammar LexicalAudit

def leading : List Atom → List (List Nat)
  | .word text :: rest => text :: leading rest
  | .look .. :: rest | .noLT :: rest => leading rest
  | _ => []

theorem initial (d : Derivation c (productions c) env body ts rest) :
    leading body <+: ts.map (fun t => t.text.map Fin.val) := by
  induction d with
  | word eq _ ih => exact List.cons_prefix_cons.mpr ⟨eq.symm,ih⟩
  | look _ _ ih | noLT _ _ ih => exact ih
  | _ => exact List.nil_prefix

def overlap (r s : Rule) :=
  (leading r.rhs).isPrefixOf (leading s.rhs) || (leading s.rhs).isPrefixOf (leading r.rhs)

private theorem overlap_of (d : Derivation c (productions c) env r.rhs ts rest)
    (e : Derivation c (productions c) env s.rhs ts rest) : overlap r s = true := by
  apply Bool.or_eq_true_iff.mpr
  exact (List.prefix_or_prefix_of_prefix (initial d) (initial e)).imp
    List.isPrefixOf_iff_prefix.mpr List.isPrefixOf_iff_prefix.mpr

private def separated : List Rule → Bool
  | [] => true
  | r :: rs => !(rs.any (overlap r)) && separated rs

private theorem separated_eq (h : separated rs = true) (a : r ∈ rs) (b : s ∈ rs)
    (d : Derivation c (productions c) env r.rhs ts rest)
    (e : Derivation c (productions c) env s.rhs ts rest) : r = s := by
  induction rs with
  | nil => contradiction
  | cons t rs ih =>
    obtain ⟨none,tail⟩ := Bool.and_eq_true_iff.mp h
    have absent : rs.any (overlap t) = false := by simpa using none
    have bad := List.any_eq_false.mp absent
    rcases List.mem_cons.mp a with rfl|a' <;> rcases List.mem_cons.mp b with rfl|b'
    · rfl
    · exact (bad _ b' (overlap_of d e)).elim
    · exact (bad _ a' (overlap_of e d)).elim
    · exact ih tail a' b'

private def optional : Atom → Bool
  | .opt _ => true
  | _ => false

private def tagList (c : Config) (env : Env) : Atom → List Tag
  | .word _ | .chars _ | .char _ => [.word]
  | .token nt _ => [.token nt]
  | .call nt args => [.call nt (bindArgs c env args)]
  | _ => []

private theorem tags_fixed (d : Derivation c (productions c) env body ts rest)
    (no : body.any optional = false) :
    d.forest.map tag = body.flatMap (tagList c env) := by
  induction d with
  | done => rfl
  | skip | take => contradiction
  | word _ _ ih | char _ _ ih | token _ _ _ ih | chars _ _ ih | call _ _ _ _ _ _ ih
  | look _ _ ih | noLT _ _ ih =>
    simp only [Derivation.forest,List.map_cons,tag,List.flatMap_cons,tagList,
      ih (Bool.or_eq_false_iff.mp no).2,List.singleton_append,List.nil_append]

/-- Distinct direct child symbols require either an optional symbol
or a pair of rules with compatible initial terminal sequences. -/
def canChoose (c : Config) (nt : NT) :=
  let rs := productions c nt
  !separated rs || rs.any fun r => r.rhs.any optional

theorem choice_possible
    (p : Licensed c nt env ts rest xs) (q : Licensed c nt env ts rest ys)
    (ne : xs.map tag ≠ ys.map tag) : canChoose c nt = true := by
  obtain ⟨r,a,_,_,d,rfl⟩ := p
  obtain ⟨s,b,_,_,e,rfl⟩ := q
  cases impossible : canChoose c nt <;> try rfl
  unfold canChoose at impossible
  obtain ⟨sep,no⟩ := Bool.or_eq_false_iff.mp impossible
  simp at sep
  have absent := Bool.eq_false_iff.mpr (List.any_eq_false.mp no r a)
  cases separated_eq sep a b d e
  exact (ne ((tags_fixed d absent).trans (tags_fixed e absent).symm)).elim




def possible (c : Config) (nt : NT) := canChoose c nt || canSplit c nt

def symbols :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).map NT.ofNat

def candidates (c : Config) := symbols.filter (possible c)

theorem listed (syn : syntactic nt = true) (h : possible c nt = true) :
    nt ∈ candidates c := by
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨nt.ctorIdx,?_,?_⟩,h⟩
  · have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  · cases nt <;> rfl

def SyntaxFork (c : Config) (w : Stream) :=
  ∃ nt ∈ candidates c, ∃ env ts rest xs ys,
    Interval w (ts ++ rest) ∧
    Licensed c nt env ts rest xs ∧ Licensed c nt env ts rest ys ∧
    ((canChoose c nt = true ∧ xs.map tag ≠ ys.map tag) ∨
      (canSplit c nt = true ∧ xs.map tag = ys.map tag ∧ xs.map width ≠ ys.map width))

theorem LocalFork.classify (h : LocalFork c w) : LexicalFork c w ∨ SyntaxFork c w := by
  rcases h with lex | ⟨nt,syn,_,_,_,_,_,region,p,q,diff⟩ | ⟨nt,syn,_,_,_,_,_,region,p,q,tags,diff⟩
  · exact .inl lex
  · have openChoice := choice_possible p q diff
    exact .inr ⟨nt,listed syn (Bool.or_eq_true_iff.mpr (.inl openChoice)),_,_,_,_,_,region,p,q,
      .inl ⟨openChoice,diff⟩⟩
  · have openSplit := split_possible syn p q tags diff
    exact .inr ⟨nt,listed syn (Bool.or_eq_true_iff.mpr (.inr openSplit)),_,_,_,_,_,region,p,q,
      .inr ⟨openSplit,tags,diff⟩⟩

open SourceRejection SourceCode

/-- A failure of agreement forces a concrete local divergence. The
lexical case reparses the whole text of one token. The syntactic case
uses a checked candidate from a finite subset of the grammar and
retains the exact consumed part and remaining lookahead. -/
theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      (LexicalFork (entry.config f) tokens ∨ SyntaxFork (entry.config f) tokens) := by
  have amb : Ambiguous entry f src := Classical.byContradiction fun no => h (unambiguous no)
  obtain ⟨_,_,_,_,lex,p,fork⟩ := ambiguity_local amb
  exact ⟨_,_,_,_,lex,p,fork.classify⟩

end Ecma262.Runtime.SourceAgreement.Localization
