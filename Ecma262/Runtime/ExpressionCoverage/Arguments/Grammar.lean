module

public import Ecma262.Runtime.ExpressionCoverage.Member.Common
public import Ecma262.Runtime.ArgumentAudit.Translation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arguments
open Grammar ArgumentAudit ASI SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k j : NT} {x y : Node} {xs : List Node}
    {ts : Grammar.Stream} {ρ : Env} {path : List Nat} {args : List Element}

/-- An actual operand position in the outer argument list. Expressions
inside an operand do not themselves count as additional arguments. -/
def Operand (x y : Node) : Prop :=
  ∃ path args a, Layout x path args ∧ a ∈ args ∧ a.tree = y

private theorem smaller (p : Layout x path args) (h : a ∈ args) : sizeOf a.tree < sizeOf x := by
  induction p with
  | single | spread => cases List.mem_singleton.mp h; simp; omega
  | more _ _ ih | moreSpread _ _ _ ih =>
    rcases List.mem_append.mp h with left|right
    · have sub := ih left
      simp; omega
    · cases List.mem_singleton.mp right
      simp; omega
  | empty => contradiction
  | parens _ _ _ ih | trailing _ _ _ _ ih =>
    have sub := ih h
    simp; omega

theorem Operand.smaller (p : Operand x y) : sizeOf y < sizeOf x := by
  obtain ⟨_,_,_,shape,m,rfl⟩ := p
  exact Arguments.smaller shape m

theorem address (p : Layout x path args) (h : a ∈ args) :
    ∃ pos, a.path = pos.reverse ++ path ∧ AnnexC.occurrence x pos = some a.tree := by
  induction p with
  | single => cases List.mem_singleton.mp h; exact ⟨[0],rfl,rfl⟩
  | spread => cases List.mem_singleton.mp h; exact ⟨[1],rfl,rfl⟩
  | more _ _ ih =>
    rcases List.mem_append.mp h with left|right
    · obtain ⟨pos,eq,found⟩ := ih left
      exact ⟨0::pos,by rw [List.reverse_cons,List.append_assoc]; exact eq,found⟩
    · cases List.mem_singleton.mp right
      exact ⟨[2],rfl,rfl⟩
  | moreSpread _ _ _ ih =>
    rcases List.mem_append.mp h with left|right
    · obtain ⟨pos,eq,found⟩ := ih left
      exact ⟨0::pos,by rw [List.reverse_cons,List.append_assoc]; exact eq,found⟩
    · cases List.mem_singleton.mp right
      exact ⟨[3],rfl,rfl⟩
  | empty => contradiction
  | parens _ _ _ ih | trailing _ _ _ _ ih =>
    obtain ⟨pos,eq,found⟩ := ih h
    exact ⟨1::pos,by rw [List.reverse_cons,List.append_assoc]; exact eq,found⟩

theorem Operand.descendant (p : Operand x y) : ∃ path, AnnexC.occurrence x path = some y := by
  obtain ⟨_,_,_,shape,m,rfl⟩ := p
  obtain ⟨pos,_,found⟩ := address shape m
  exact ⟨pos,found⟩

def Inputs (ctx : Context) (args : List Element) : Prop :=
  ∀ a ∈ args, Input ctx .AssignmentExpression a.tree

def Form (ctx : Context) (x : Node) (path : List Nat) :=
  ∃ args, Layout x path args ∧ Inputs ctx args

private theorem push (p : Inputs ctx args) (next : Input ctx .AssignmentExpression x) :
    Inputs ctx (args ++ [⟨x,path,spread⟩]) := by
  intro a h
  rcases List.mem_append.mp h with left|right
  · exact p _ left
  · cases List.mem_singleton.mp right; exact next

private theorem child (v : Valid ctx (.production k ts ρ xs)) (kind : k = .Arguments ∨ k = .ArgumentList)
    (m : x ∈ xs) (sub : Retained ctx.grammar j x) : Input ctx j x := by
  refine ⟨sub,v.child m ?_⟩
  intro rest
  rcases kind with rfl|rfl <;> cases ctx.cfg.strict <;> cases x <;> rfl

theorem grammar (p : Input ctx k (.production k ts ρ xs))
    (kind : k = .Arguments ∨ k = .ArgumentList) :
    ∃ atoms ∈ rows ctx.grammar k, Row ctx.grammar atoms xs := by
  have h := p.generated
  generalize eq : Node.production k ts ρ xs = x at h
  cases h with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k := by rcases kind with rfl|rfl <;> rfl
    obtain ⟨row,mem,f⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,StatementAudit.Bindings.project f (StatementAudit.unchanged _) mask⟩
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,StatementAudit.Bindings.project f below mask⟩
    | assignment _ _ context =>
      rcases kind with rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => contradiction

theorem listForm {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (p : Input ctx .ArgumentList (.production .ArgumentList ts ρ xs)) (path : List Nat) :
    Form ctx (.production .ArgumentList ts ρ xs) path := by
  obtain ⟨row,mem,h⟩ := grammar p (.inr rfl)
  change row ∈ [_,_,_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · cases h with
    | call sub tail =>
      cases tail
      refine ⟨_,.single,?_⟩
      intro a m
      cases List.mem_singleton.mp m
      exact child p.valid (.inr rfl) (.head _) sub
  · cases h with
    | word dots more =>
      cases more with
      | call sub tail =>
        cases tail
        refine ⟨_,.spread dots,?_⟩
        intro a m
        cases List.mem_singleton.mp m
        exact child p.valid (.inr rfl) (.tail _ (.head _)) sub
  · cases h with
    | call left more =>
      cases more with
      | word comma more =>
        cases more with
        | call sub tail =>
          cases tail
          obtain ⟨_,shape,prev⟩ := listForm (child p.valid (.inr rfl) (.head _) left) (0::path)
          exact ⟨_,.more shape comma,push prev
            (child p.valid (.inr rfl) (.tail _ (.tail _ (.head _))) sub)⟩
  · cases h with
    | call left more =>
      cases more with
      | word comma more =>
        cases more with
        | word dots more =>
          cases more with
          | call sub tail =>
            cases tail
            obtain ⟨_,shape,prev⟩ := listForm (child p.valid (.inr rfl) (.head _) left) (0::path)
            exact ⟨_,.moreSpread shape comma dots,push prev
              (child p.valid (.inr rfl) (.tail _ (.tail _ (.tail _ (.head _)))) sub)⟩
termination_by sizeOf xs
decreasing_by all_goals simp_all; omega

theorem form (p : Input ctx .Arguments x) (path : List Nat) : Form ctx x path := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,mem,h⟩ := grammar p (.inl rfl)
  change row ∈ [_,_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · cases h with
    | word l more =>
      cases more with
      | word u tail =>
        cases tail
        exact ⟨_,.empty l u,by intro a m; contradiction⟩
  · cases h with
    | word l more =>
      cases more with
      | call sub more =>
        cases more with
        | word u tail =>
          cases tail
          obtain ⟨_,shape,prev⟩ := listForm (child p.valid (.inl rfl) (.tail _ (.head _)) sub) (1::path)
          exact ⟨_,.parens l shape u,prev⟩
  · cases h with
    | word l more =>
      cases more with
      | call sub more =>
        cases more with
        | word comma more =>
          cases more with
          | word u tail =>
            cases tail
            obtain ⟨_,shape,prev⟩ := listForm (child p.valid (.inl rfl) (.tail _ (.head _)) sub) (1::path)
            exact ⟨_,.trailing l shape comma u,prev⟩

end Ecma262.Runtime.ExpressionCoverage.Arguments
