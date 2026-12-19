module

public import Ecma262.Grammar.SupplementalFailure
public import Ecma262.Grammar.SourceCode

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SuperAudit
open Grammar ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Kind (q : NT) := q = .SuperCall ∨ q = .SuperProperty

def keyword := [115,117,112,101,114]

def Begins (xs : List Node) : Prop :=
  ∃ t tail, xs = .terminal [t] :: tail ∧ t.text.map Fin.val = keyword

/-- Only a syntactic production can match either query, and it must
start with the actual terminal. Lexical children of a token are outside
the domain of Contains. -/
inductive Proper : Node → Prop where
  | terminal : Proper (.terminal ts)
  | token (lexical : ¬Kind nt) : Proper (.token nt t ns)
  | production (first : Kind nt → Begins ns) (children : ∀ x ∈ ns, Proper x) :
      Proper (.production nt ts ρ ns)

private def lexical : Atom → Bool
  | .token nt _ => !(nt == .SuperCall || nt == .SuperProperty)
  | .opt x => lexical x
  | _ => true

/-- Check the generated rows for both Annex B and the main grammar.
A raw token node spelled SuperCall would defeat the implication on an
arbitrary hand-built tree. -/
private theorem token_goals (c : Config) (nt : NT) :
    (productions c nt).all (fun r => r.rhs.all lexical) = true := by
  cases nt <;> first | rfl | (rcases c with ⟨_|_,_|_,_|_,_|_,_,_⟩ <;> rfl)

variable {c : Config} {nt : NT} {r : Rule} {ρ : Env} {ts rest : Stream}
  {xs ys : List Node} {x y : Node}

private theorem begins (rule : r ∈ productions c nt)
    (sub : Derivation c (productions c) ρ r.rhs ts rest)
    (kind : Kind nt) : Begins sub.forest := by
  rcases kind with rfl|rfl
  · change _ ∈ rulesSuperCall at rule
    cases List.mem_singleton.mp rule
    cases sub with | word kw _ => exact ⟨_,_,rfl,kw⟩
  · change _ ∈ rulesSuperProperty at rule
    simp only [rulesSuperProperty,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
    all_goals cases sub with | word kw _ => exact ⟨_,_,rfl,kw⟩

private theorem derived (d : Derivation c (productions c) ρ body ts rest)
    (ok : body.all lexical = true) : ∀ x ∈ d.forest, Proper x := by
  induction d with
  | done => simp [Derivation.forest]
  | chars _ _ ih | word _ _ ih | char _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨.terminal,ih (Bool.and_eq_true_iff.mp (List.all_cons ▸ ok)).2⟩
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (Bool.and_eq_true_iff.mp (List.all_cons ▸ ok)).2
  | take _ ih => exact ih ok
  | call rule _ sub _ _ inner tail =>
    exact List.forall_mem_cons.mpr ⟨.production (begins rule sub)
      (inner (List.all_eq_true.mp (token_goals _ _) _ rule)),tail (Bool.and_eq_true_iff.mp (List.all_cons ▸ ok)).2⟩
  | token _ _ _ tail =>
    obtain ⟨ok,later⟩ := Bool.and_eq_true_iff.mp (List.all_cons ▸ ok)
    refine List.forall_mem_cons.mpr ⟨.token ?_,tail later⟩
    rintro (rfl|rfl) <;> contradiction

theorem Proper.parsed (p : Parse c goal args ts) : Proper (root p) := by
  cases p with
  | call rule _ sub _ done =>
    cases done
    exact .production (begins rule sub)
      (derived sub (List.all_eq_true.mp (token_goals _ _) _ rule))

end Ecma262.Runtime.SuperAudit
