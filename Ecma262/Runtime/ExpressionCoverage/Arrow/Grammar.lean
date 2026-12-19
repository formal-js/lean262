module

public import Ecma262.Runtime.ExpressionCoverage.Primary.Grammar
public import Ecma262.Runtime.ArrowAudit.Concise

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrow
open Grammar ASI ArrowAudit SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row project)
open ParameterAudit (Frame)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def kinds : List NT := [.ArrowFunction,.AsyncArrowFunction]

variable {ctx : Context} {c : Config} {k j : NT} {x y head params body : Node} {xs ys : List Node}
    {ts us es l u : Stream} {ρ σ : Env} {f : Frame} {async : Bool}

theorem shape (p : Input ctx k x) (m : k ∈ kinds) : HasShape k x := by
  have complete := p.valid.complete
  cases p.generated with
  | make lic step mask =>
    rw [fullyRefined_restore] at complete
    obtain ⟨rule,mem,_,_,d,rfl⟩ := lic
    simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact generated_ordinary mem d step complete mask
    · exact generated_async mem d step complete mask

private def levels := kinds ++ [.ExpressionBody,.ConciseBody,.AsyncConciseBody,.AsyncFunctionBody]

private theorem row_length (h : Row c row xs) : row.length = xs.length := by
  induction h <;> simp_all

private theorem replace (h : Row c (.call k args :: row) (x :: xs))
    (new : Retained c .AsyncArrowHead y) :
    Row c (.call .AsyncArrowHead [] :: row) (y :: xs) := by
  cases h with
  | call _ tail =>
    cases new with
    | make p a marks =>
      have yes := Retained.make p a marks
      cases a <;> exact .call yes tail

private theorem projected (gen : Retained c k (.production k ts ρ xs))
    (m : k ∈ levels) :
    ∃ row, Row c row xs ∧ (k = .AsyncFunctionBody → row ∈ rows c k) := by
  generalize e : Node.production k ts ρ xs = x at gen
  cases gen with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k = true := by
      simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨row,member,fit⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at e; cases e
      exact ⟨row,project fit (Ecma262.Grammar.RefinesChildren.refl _ _) mask,fun _ => member⟩
    | production below =>
      rw [LegacyAudit.production] at e; cases e
      exact ⟨row,project fit below mask,fun _ => member⟩
    | asyncArrow cover kind _ parse sub bd =>
      rw [LegacyAudit.production] at e; cases e
      change row ∈ [_,_] at member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      have old := project fit (.cons .unchanged (.cons .unchanged (.cons bd .nil))) mask
      simp only [LegacyAudit.restored] at old ⊢
      rcases member with rfl|rfl
      · have no := row_length old
        simp at no
      · rw [←sub.span,root_span]
        exact ⟨_,replace old (Primary.fromParse parse sub mask),by intro; contradiction⟩
    | assignment _ _ use =>
      simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at use
    | _ => simp [levels,kinds] at m

private theorem child (gen : Retained c k (.production k ts ρ xs))
    (m : k ∈ levels) (mem : .production j us σ ys ∈ xs) :
    Retained c j (.production j us σ ys) := by
  obtain ⟨_,row,_⟩ := projected gen m
  exact Ecma262.Runtime.StatementAudit.Bindings.Row.mem_retained row mem

theorem generatedBody (p : Input ctx k x) (form : Shape k x head params body) :
    Retained ctx.grammar (bodyGoal (k == .AsyncArrowFunction)) body := by
  have h := form.bodyForm
  cases form <;> cases h
  all_goals
    first
    | exact child p.generated (by decide) (.tail _ (.tail _ (.head _)))
    | exact child p.generated (by decide) (.tail _ (.tail _ (.tail _ (.head _))))

theorem generatedExpr (p : Input ctx k x)
    (form : Shape k x head params (expression (k == .AsyncArrowFunction) ts ρ es σ f)) :
    Input ctx .AssignmentExpression (f.node .AssignmentExpression) := by
  have gen := generatedBody p form
  have e := child gen (by cases k == .AsyncArrowFunction <;> decide) (.head _)
  refine ⟨child e (by decide) (.head _),?_⟩
  cases form
  all_goals
    first
    | apply Valid.child (y := f.node .AssignmentExpression)
        (Valid.child (Valid.child p.valid (.tail _ (.tail _ (.head _))) ?_) (.head _) ?_) (.head _)
    | apply Valid.child (y := f.node .AssignmentExpression)
        (Valid.child (Valid.child p.valid (.tail _ (.tail _ (.tail _ (.head _)))) ?_) (.head _) ?_) (.head _)
  all_goals intro rest; cases ctx.cfg.strict <;> rfl

theorem generatedBlock (p : Input ctx k x)
    (form : Shape k x head params (block (k == .AsyncArrowFunction) ts ρ l f u)) :
    Retained ctx.grammar (blockGoal (k == .AsyncArrowFunction))
      (f.node (blockGoal (k == .AsyncArrowFunction))) :=
  child (generatedBody p form) (by cases k == .AsyncArrowFunction <;> decide) (.tail _ (.head _))

theorem async_block (p : Retained c .AsyncFunctionBody (f.node .AsyncFunctionBody)) :
    ∃ g : Frame, f.children = [g.node .FunctionBody] ∧
      Retained c .FunctionBody (g.node .FunctionBody) := by
  obtain ⟨row,h,m⟩ := projected p (by decide)
  have mem := m rfl
  change row ∈ [[Atom.call .FunctionBody [.off .Yield,.on .Await]]] at mem
  obtain rfl := List.mem_singleton.mp mem
  rcases f with ⟨_,_,_⟩
  cases h with
  | call gen tail =>
    cases tail
    exact ⟨⟨_,_,_⟩,rfl,gen⟩

end Ecma262.Runtime.ExpressionCoverage.Arrow
