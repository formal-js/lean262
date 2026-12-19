module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Compiler
public import Ecma262.Runtime.StatementAudit.Action

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks
open Grammar ASI SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k j : NT} {x y : Node} {ts us : Stream}
    {ρ σ : Env} {xs ys : List Node}

def item (x : Node) : Bool :=
  match x with
  | .production .StatementListItem _ _ [.production .Statement _ _ [.production k _ _ _]] =>
    StatementAudit.simpleKinds.contains k
  | _ => false

def statements : Node → Bool
  | .production .StatementList _ _ [last] => item last
  | .production .StatementList _ _ [prior,last] => statements prior && item last
  | _ => false
termination_by x => sizeOf x
decreasing_by simp; omega

def simple (x : Node) : Bool :=
  match x with
  | .production .ClassStaticBlock _ _ [.terminal _,.terminal _,
      .production .ClassStaticBlockBody _ _ [.production .ClassStaticBlockStatementList _ _ xs],
      .terminal _] =>
    match xs with
    | [] => true
    | [list] => statements list
    | _ => false
  | _ => false

def Simple (root : Node) : Prop :=
  ∀ y, Below root y → y.symbol = some .ClassStaticBlock → simple y = true

def levels := [NT.ClassStaticBlock,.ClassStaticBlockBody,.ClassStaticBlockStatementList,
  .StatementList,.StatementListItem,.Statement,.ExpressionStatement,.ThrowStatement,
  .DebuggerStatement,.EmptyStatement]

/-- Recover the actual row, including terminal spellings and all
supplemental replacements, for each level of the static block. -/
theorem row (p : Input ctx k (.production k ts ρ xs)) (level : k ∈ levels) :
    ∃ r ∈ rows ctx.grammar k, Row ctx.grammar r xs := by
  have gen := p.generated
  generalize eq : Node.production k ts ρ xs = y at gen
  cases gen with
  | make lic step mask =>
    have syntactic : LexicalAudit.syntactic k := by
      simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
      rcases level with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨r,mem,fit⟩ := Layouts.layout syntactic lic
    refine ⟨_,mem,?_⟩
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact StatementAudit.Bindings.project fit (StatementAudit.unchanged _) _
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact StatementAudit.Bindings.project fit below _
    | assignment _ _ context =>
      simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
      rcases level with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => contradiction

theorem sub (p : Input (strict ctx) k (.production k ts ρ xs)) (level : k ∈ levels)
    (mem : Node.production j us σ ys ∈ xs) : Input (strict ctx) j (.production j us σ ys) := by
  obtain ⟨_,_,fit⟩ := row p level
  exact ⟨Objects.called fit mem,p.valid.child mem (fun _ => rfl)⟩

theorem leaf (p : Input (strict ctx) k (.production k ts ρ xs))
    (kind : k ∈ StatementAudit.simpleKinds) : StatementAudit.Simple k xs := by
  obtain ⟨r,m,fit⟩ := row p (by
    simp only [StatementAudit.simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> decide)
  simp only [StatementAudit.simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl
  all_goals
    change r ∈ [_] at m
    cases List.mem_singleton.mp m
  · cases fit with | word _ z => cases z; exact .empty
  · cases fit with | word _ more =>
    cases more with | word _ z => cases z; exact .debugger
  · cases fit with | call _ more =>
    cases more with | word _ z => cases z; exact .expression
  · cases fit with | word _ first =>
    cases first with | call _ more =>
    cases more with | word _ z => cases z; exact .thrown

end Ecma262.Runtime.ExpressionCoverage.Classes.StaticBlocks
