module

public import Ecma262.Runtime.ExpressionCoverage.Arrays.Operand

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrays
open Grammar ASI SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)
open ArrayLiteralAudit (OperandSite Slot Elision Item Elements Layout)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {k j : NT} {x : Node} {xs : List Node}
    {ts : Grammar.Stream} {ρ : Env} {slots more : List Slot}

def Inputs (ctx : Context) (slots : List Slot) : Prop :=
  ∀ s, Occurs s slots → Input ctx .AssignmentExpression s.tree

theorem Inputs.append (p : Inputs ctx slots) (q : Inputs ctx more) : Inputs ctx (slots ++ more) :=
  fun s mem => (occurs_append.mp mem).elim (p s) (q s)

theorem holes : Inputs ctx [.holes n] :=
  fun _ h => False.elim (occurs_holes h)

def Form (ctx : Context) (x : Node) (path : List Nat) :=
  ∃ slots, Layout x path slots ∧ Inputs ctx slots

private def levels := [NT.ArrayLiteral,.Elision,.ElementList,.SpreadElement]

private theorem child (v : Valid ctx (.production k ts ρ xs)) (kind : k ∈ levels)
    (m : x ∈ xs) (sub : Retained ctx.grammar j x) : Input ctx j x := by
  refine ⟨sub,v.child m ?_⟩
  intro rest
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl <;> cases ctx.cfg.strict <;> cases x <;> rfl

/-- Use the grammar rows after optional expansion. Project each call
through both supplemental refinement and the original ASI mask. -/
private theorem grammar (p : Input ctx k (.production k ts ρ xs)) (kind : k ∈ levels) :
    ∃ atoms ∈ rows ctx.grammar k, Row ctx.grammar atoms xs := by
  have h := p.generated
  generalize eq : Node.production k ts ρ xs = x at h
  cases h with
  | make lic step mask =>
    simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at kind
    have syn : LexicalAudit.syntactic k := by rcases kind with rfl|rfl|rfl|rfl <;> rfl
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
      rcases kind with rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => contradiction

theorem elision {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (p : Input ctx .Elision (.production .Elision ts ρ xs)) :
    ∃ n, Elision (.production .Elision ts ρ xs) n := by
  obtain ⟨row,mem,h⟩ := grammar p (by decide)
  change row ∈ [_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · cases h with
    | word comma tail =>
      cases tail
      exact ⟨_,.one comma⟩
  · cases h with
    | call left tail =>
      cases tail with
      | word comma tail =>
        cases tail
        obtain ⟨_,gap⟩ := elision (child p.valid (by decide) (.head _) left)
        exact ⟨_,.next gap comma⟩
termination_by sizeOf xs
decreasing_by subst xs; simp; omega

private theorem item (path : List Nat) (p : Input ctx k x)
    (m : k = .AssignmentExpression ∨ k = .SpreadElement) :
    ∃ a, Item x path a ∧ Inputs ctx [a] := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  rcases m with rfl|rfl
  · refine ⟨_,.single rfl,?_⟩
    intro s hit
    simp [Occurs] at hit
    subst s
    exact p
  · obtain ⟨row,mem,h⟩ := grammar p (by decide)
    change row ∈ [_] at mem
    cases List.mem_singleton.mp mem
    cases h with
    | word dots tail =>
      cases tail with
      | call sub tail =>
        cases tail
        refine ⟨_,.spread dots rfl,?_⟩
        intro s hit
        simp [Occurs] at hit
        subst s
        exact child p.valid (by decide) (.tail _ (.head _)) sub

/-- The two optional leading gaps and the two optional internal gaps
expand to eight rows, paired here by single versus spread. -/
theorem elements {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (p : Input ctx .ElementList (.production .ElementList ts ρ xs)) (path : List Nat) :
    ∃ slots, Elements (.production .ElementList ts ρ xs) path slots ∧ Inputs ctx slots := by
  obtain ⟨row,mem,h⟩ := grammar p (by decide)
  change row ∈ [_,_,_,_,_,_,_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases h
    rename_i first tail
    first
    | cases tail
      obtain ⟨_,term,ok⟩ := item (0::path) (child p.valid (by decide) (.head _) first) (by decide)
      exact ⟨_,.first term,ok⟩
    | cases tail with
      | call sub tail =>
        cases tail
        obtain ⟨_,gap⟩ := elision (child p.valid (by decide) (.head _) first)
        obtain ⟨_,term,ok⟩ := item (1::path)
          (child p.valid (by decide) (.tail _ (.head _)) sub) (by decide)
        exact ⟨_,.start gap term,holes.append ok⟩
    | skip
  all_goals
    cases tail
    rename_i comma tail
    cases tail
    rename_i sub tail
    obtain ⟨_,prev,ok⟩ := elements (child p.valid (by decide) (.head _) first) (0::path)
  all_goals
    first
    | cases tail
      obtain ⟨_,term,valid⟩ := item (2::path)
        (child p.valid (by decide) (.tail _ (.tail _ (.head _))) sub) (by decide)
      exact ⟨_,.more prev comma term,ok.append valid⟩
    | cases tail with
      | call last tail =>
        cases tail
        obtain ⟨_,gap⟩ := elision (child p.valid (by decide) (.tail _ (.tail _ (.head _))) sub)
        obtain ⟨_,term,valid⟩ := item (3::path)
          (child p.valid (by decide) (.tail _ (.tail _ (.tail _ (.head _)))) last) (by decide)
        exact ⟨_,.middle prev comma gap term,(ok.append holes).append valid⟩
termination_by sizeOf xs
decreasing_by all_goals subst xs; simp; omega

theorem form (p : Input ctx .ArrayLiteral x) (path : List Nat) : Form ctx x path := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,mem,h⟩ := grammar p (by decide)
  change row ∈ [_,_,_,_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  all_goals
    cases h
    rename_i lb body
    cases body
  · rename_i rb tail
    cases tail
    exact ⟨_,.empty lb rb,by intro s hit; simp [Occurs] at hit⟩
  · rename_i sub body
    cases body with
    | word rb tail =>
      cases tail
      obtain ⟨_,gap⟩ := elision (child p.valid (by decide) (.tail _ (.head _)) sub)
      exact ⟨_,.holes lb gap rb,holes⟩
  all_goals
    rename_i sub body
    obtain ⟨_,items,ok⟩ := elements (child p.valid (by decide) (.tail _ (.head _)) sub) (1::path)
    cases body
  · rename_i rb tail
    cases tail
    exact ⟨_,.list lb items rb,ok⟩
  all_goals
    rename_i comma body
    cases body
  · rename_i rb tail
    cases tail
    exact ⟨_,.trailing lb items comma rb,ok⟩
  · rename_i extra body
    cases body with
    | word rb tail =>
      cases tail
      obtain ⟨_,gap⟩ := elision (child p.valid (by decide)
        (.tail _ (.tail _ (.tail _ (.head _)))) extra)
      exact ⟨_,.endGap lb items comma gap rb,ok.append holes⟩

end Ecma262.Runtime.ExpressionCoverage.Arrays
