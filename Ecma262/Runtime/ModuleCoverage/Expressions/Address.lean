module

public import Ecma262.Runtime.ExpressionCoverage.Typed

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Expressions
open Grammar ASI StatementAudit.Bindings
open SourceAgreement.Localization (Licensed)
open AnnexC (occurrence)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A token atom always requests a lexical goal, even when the grammar
row itself comes from an optional production or a web extension. -/
private def lexicalTokens : Atom → Bool
  | .token k _ => !LexicalAudit.syntactic k
  | .opt a => lexicalTokens a
  | _ => true

set_option maxHeartbeats 7000000 in
private theorem allRows (c : Config) (nt : NT) :
    (productions c nt).all (fun r => r.rhs.all lexicalTokens) = true := by
  cases nt <;> first | rfl | (rw [productions]; split <;> rfl)

/-- The exact derivation concept needed for walking arbitrary positions,
including lexical children whose indices are source characters. -/
private inductive Original (c : Config) : Node → Prop where
  | terminal : Original c (.terminal ts)
  | token (lex : LexicalAudit.syntactic k = false) (d : Derivation c (productions c) env [.call k args] (input t.text) []) :
      Original c (.token k t d.forest)
  | production (d : Licensed c k ρ ts rest xs) : Original c (.production k ts ρ xs)

variable {c : Config} {k : NT} {x y tree : Node} {xs ys : List Node} {a : List Argument}
    {ts : Grammar.Stream} {ρ : Env} {src : Source} {path : List Nat}

private theorem original_forest (d : Derivation c (productions c) ρ body ts rest)
    (fit : body.all lexicalTokens = true) :
    ∀ x ∈ d.forest, Original c x := by
  induction d with
  | done => intro x h; cases h
  | call rule en sub check _ _ ih =>
    exact List.forall_mem_cons.mpr
      ⟨.production ⟨_,rule,en,check,sub,rfl⟩,ih (Bool.and_eq_true_iff.mp fit).2⟩
  | token sub _ _ ih =>
    obtain ⟨ok,later⟩ := Bool.and_eq_true_iff.mp fit
    exact List.forall_mem_cons.mpr ⟨.token ((Bool.not_eq_true' _).mp ok) sub,ih later⟩
  | chars _ _ ih | char _ _ ih | word _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨.terminal,ih (Bool.and_eq_true_iff.mp fit).2⟩
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (Bool.and_eq_true_iff.mp fit).2
  | take _ ih => exact ih fit

private theorem original (d : Parse c k a ts) : Original c (Grammar.root d) := by
  cases d with
  | call rule en sub check next =>
    cases next
    simp only [Grammar.root,List.append_nil]
    exact .production ⟨_,rule,en,check,sub,rfl⟩

private theorem Original.children (p : Original c x) : ∀ y ∈ x.children, Original c y := by
  cases p with
  | terminal => intro y h; cases h
  | token _ d => exact original_forest d rfl
  | production lic =>
    obtain ⟨_,m,_,_,d,rfl⟩ := lic
    exact original_forest d (List.all_eq_true.mp (allRows c _) _ m)

private def Refined (c : Config) (y : Node) := ∃ x, Original c x ∧ Refines c x y

private theorem refined_list (steps : RefinesChildren c xs ys) (p : ∀ x ∈ xs, Original c x) :
    ∀ y ∈ ys, Refined c y := by
  induction steps using RefinesChildren.rec (motive_1 := fun _ _ _ => True) with
  | nil => intro y h; cases h
  | cons head _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨⟨_,p _ (.head _),head⟩,ih (fun _ m => p _ (.tail _ m))⟩
  | _ => trivial

private theorem Refined.children (p : Refined c y) : ∀ z ∈ y.children, Refined c z := by
  obtain ⟨x,o,step⟩ := p
  have h := o.children
  cases step with
  | unchanged => exact fun _ m => ⟨_,h _ m,.unchanged⟩
  | production below => exact refined_list below h
  | grouping _ _ parse sub | callMember _ _ parse sub
  | awaitExpression _ _ parse sub | arrow _ _ parse sub =>
    exact List.forall_mem_singleton.mpr ⟨_,original parse,sub⟩
  | asyncArrow _ _ _ parse sub body =>
    refine List.forall_mem_cons.mpr ⟨⟨_,original parse,sub⟩,List.forall_mem_cons.mpr
      ⟨⟨_,h _ (.tail _ (.head _)),.unchanged⟩,?_⟩⟩
    exact List.forall_mem_singleton.mpr ⟨_,h _ (.tail _ (.tail _ (.head _))),body⟩
  | awaitUsing _ _ parse body =>
    refine List.forall_mem_cons.mpr ⟨⟨_,original parse,.unchanged⟩,List.forall_mem_cons.mpr
      ⟨⟨_,h _ (.tail _ (.head _)),body⟩,?_⟩⟩
    exact List.forall_mem_singleton.mpr ⟨_,h _ (.tail _ (.tail _ (.head _))),.unchanged⟩
  | assignment _ _ _ parse sub rest =>
    intro z m
    rcases List.mem_append.mp m with first|later
    · exact ⟨_,h _ (List.mem_append_left _ first),.unchanged⟩
    rcases List.mem_cons.mp later with rfl|last
    · exact ⟨_,original parse,sub⟩
    · exact refined_list rest (fun _ old => h _ (List.mem_append_right _ (.tail _ old))) _ last

private theorem from_mask (h : x ∈ LegacyAudit.restored marks xs) :
    ∃ y ∈ xs, ∃ localMask, x = restoreSpans localMask y := by
  induction xs generalizing marks with
  | nil => cases h
  | cons z rest ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact ⟨z,.head _,_,rfl⟩
    obtain ⟨y,m,q,eq⟩ := ih tail
    exact ⟨_,.tail _ m,q,eq⟩

private theorem unmasked_list (h : ∀ x ∈ xs, restoreSpans [] x = x) :
    LegacyAudit.restored [] xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [LegacyAudit.restored,h _ (.head _),List.drop_nil,ih (fun _ m => h _ (.tail _ m))]

theorem unmasked (x : Node) : restoreSpans [] x = x := by
  cases x with
  | token | terminal => rfl
  | production k ts ρ xs =>
    rw [LegacyAudit.production,unmasked_list (fun y mem => unmasked y)]; rfl
termination_by sizeOf x
decreasing_by have h := List.sizeOf_lt_of_mem mem; simp; omega

private def Located (c : Config) (x : Node) := ∃ y, Refined c y ∧ ∃ marks, x = restoreSpans marks y

private theorem Located.child (p : Located c x) (h : y ∈ x.children) : Located c y := by
  obtain ⟨z,q,mask,rfl⟩ := p
  cases z with
  | terminal => cases h
  | token => exact ⟨_,q.children _ h,[],(unmasked y).symm⟩
  | production =>
    rw [LegacyAudit.production] at h
    obtain ⟨z,here,marks,eq⟩ := from_mask h
    exact ⟨_,q.children _ here,marks,eq⟩

private theorem Located.at_path (p : Located c tree) (pos : occurrence tree path = some x) :
    Located c x := by
  induction path generalizing tree with
  | nil => cases pos; exact p
  | cons i path ih =>
    cases h : tree.children[i]? <;> simp [occurrence,h] at pos
    exact ih (p.child (List.mem_of_getElem? h)) pos

private theorem Located.retained (p : Located c (.production k ts ρ xs)) :
    Retained c k (.production k ts ρ xs) := by
  obtain ⟨_,⟨_,q,step⟩,mask,eq⟩ := p
  cases q with
  | terminal | token => cases step; contradiction
  | production lic =>
    have saved := Retained.make lic step mask
    cases step <;> rw [LegacyAudit.production] at eq saved <;> cases eq <;> exact saved

/-- A descendant production of any refined grammar goal retains a
licensed grammar rule, the exact suffix that was used for lookahead,
the corresponding refinement and the mask used at that occurrence.
The walk may enter a lexical subtree, a supplemental parse, or both. -/
theorem retained (d : RefinedText c goal a src tree)
    (pos : occurrence tree path = some (.production k ts ρ xs)) :
    Retained c k (.production k ts ρ xs) := by
  have loc : Located c tree := by
    cases d with
    | parsed _ parse _ step => exact ⟨_,⟨_,original parse,step.refines⟩,_,rfl⟩
  exact (loc.at_path pos).retained

private theorem tokenChild (body : Derivation c (productions c) ρ [.call k a] ts []) :
    ∃ us σ ys, body.forest = [.production k us σ ys] := by
  cases body with
  | call _ _ _ _ rest => cases rest; exact ⟨_,_,_,rfl⟩

theorem tokenContents {t : Token} (d : RefinedText c goal a src tree)
    (pos : occurrence tree path = some (.token k t xs)) : LexicalAudit.syntactic k = false ∧
    ∃ ts ρ ys, xs = [.production k ts ρ ys] := by
  have loc : Located c tree := by
    cases d with
    | parsed _ parse _ step => exact ⟨_,⟨_,original parse,step.refines⟩,_,rfl⟩
  obtain ⟨_,⟨_,q,step⟩,_,eq⟩ := loc.at_path pos
  cases q with
  | token ok body =>
    cases step; cases eq
    exact ⟨ok,tokenChild body⟩
  | terminal => cases step;contradiction
  | production => cases step <;> rw [LegacyAudit.production] at eq <;> contradiction

theorem tokenGoal {t : Token} (d : RefinedText c goal a src tree)
    (pos : occurrence tree path = some (.token k t xs)) : LexicalAudit.syntactic k = false :=
  (tokenContents d pos).1

end Ecma262.Runtime.ModuleCoverage.Expressions
