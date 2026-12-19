module

public import Ecma262.Runtime.ExpressionCoverage.Atoms.Identifier
public import Ecma262.Runtime.ExpressionCoverage.Atoms.Literal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Primary
open Grammar ASI SourceAgreement.Localization Layouts StatementAudit.Bindings LegacyAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def kinds : List NT := [.PrimaryExpression,.ParenthesizedExpression]

/-- The child grammars handled by the other expression rules, and the
two recursive positions of the primary and parenthesized rules. -/
def childKinds : List NT :=
  [.Expression,.ParenthesizedExpression,.ArrayLiteral,.ObjectLiteral,.FunctionExpression,
   .ClassExpression,.GeneratorExpression,.AsyncFunctionExpression,.AsyncGeneratorExpression,
   .TemplateLiteral]

def Ready (ctx : Context) (x : Node) : Prop :=
  ∀ y ∈ x.children, ∀ j ∈ childKinds, Input ctx j y → Typed ctx y

def direct : List NT := [.IdentifierReference,.Literal,.ArrayLiteral,.ObjectLiteral,
  .FunctionExpression,.ClassExpression,.GeneratorExpression,.AsyncFunctionExpression,
  .AsyncGeneratorExpression,.TemplateLiteral,.ParenthesizedExpression]

variable {ctx : Context} {x : Node} {k : NT} {c : Config}
    {ts us : Stream} {ρ σ : Env} {xs ys : List Node} {mask : List Bool}

inductive Head (c : Config) : List Node → Prop where
  | thisWord (word : spelling w = [116,104,105,115]) : Head c [.terminal w]
  | regexp : Head c [.token .RegularExpressionLiteral t sub]
  | operand {us : Stream} {σ : Env} {ys : List Node} (kind : j ∈ direct) (retained : Retained c j (.production j us σ ys))
      (untagged : j = .TemplateLiteral → σ .Tagged = false) :
      Head c [.production j us σ ys]

private theorem leaf {args : List Argument}
    (fit : Fits c ρ [.call k args] xs) (sub : RefinesChildren c xs ys)
    (kind : k ∈ direct) (tag : k = .TemplateLiteral → bindArgs c ρ args .Tagged = false) :
    Head c (restored mask ys) := by
  cases fit with
  | call _ lic tail =>
    cases tail
    cases sub with
    | cons step more =>
      cases more
      have child := Retained.make lic step mask
      cases step <;> rw [LegacyAudit.production] at child <;>
        simp only [restored,LegacyAudit.production] <;> exact .operand kind child tag

private theorem rowHead {row : List Atom}
    (m : row ∈ rows c .PrimaryExpression)
    (fit : Fits c ρ row xs) (sub : RefinesChildren c xs ys)
    (ok : fullyRefined (.production .PrimaryExpression ts ρ (restored mask ys)) = true) :
    Head c (restored mask ys) := by
  change row ∈ [_,_,_,_,_,_,_,_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := project fit sub mask
    generalize e : restored mask ys = out at h ⊢
    cases h with
    | word w tail => cases tail; exact .thisWord w
  all_goals first | exact leaf fit sub (by decide) (by intro h; first | contradiction | rfl) | skip
  · have h := project fit sub mask
    generalize e : restored mask ys = out at h ⊢
    cases h with
    | token tail => cases tail; exact .regexp
  · have pending := (Supplemental.complete_iff _).mp ok |>.1
    generalize e : restored mask ys = out at pending ⊢
    have h := project fit sub mask
    rw [e] at h
    cases h with
    | call _ tail => cases tail; contradiction

/-- A supplemental goal carries a fresh parse of the original token span. -/
theorem fromParse {args : List Argument} (p : Parse c k args ts)
    (step : Refines c (root p) x) (mask : List Bool) :
    Retained c k (restoreSpans mask x) := by
  cases p with
  | call r on d checked last =>
    cases last
    simp only [root,List.append_nil] at step
    exact .make ⟨_,r,on,checked,d,rfl⟩ step mask

theorem head (p : Input ctx .PrimaryExpression x) :
    ∃ ts ρ xs, x = .production .PrimaryExpression ts ρ xs ∧ Head ctx.grammar xs := by
  have ok := p.valid.complete
  cases p.generated with
  | make lic step mask =>
    obtain ⟨row,m,fit⟩ := layout rfl lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at ok ⊢
      exact ⟨_,_,_,rfl,rowHead m fit (Ecma262.Grammar.RefinesChildren.refl _ _) ok⟩
    | production below =>
      rw [LegacyAudit.production] at ok ⊢
      exact ⟨_,_,_,rfl,rowHead m fit below ok⟩
    | grouping _ _ parse sub =>
      have child := fromParse parse sub mask
      rw [LegacyAudit.production]
      simp only [restored]
      generalize eq : restoreSpans mask _ = inner at child ⊢
      cases child with
      | make q t u =>
        have yes := Retained.make q t u
        cases t <;> exact ⟨_,_,_,rfl,.operand (by decide) yes (by intro h; contradiction)⟩
    | assignment _ _ use => simp [Supplemental.assignmentContext] at use

theorem template_untagged (p : Input ctx .PrimaryExpression x)
    (mem : Node.production .TemplateLiteral ts ρ xs ∈ x.children) :
    ρ .Tagged = false := by
  obtain ⟨_,_,_,rfl,h⟩ := head p
  cases h with
  | operand _ _ tag => simp [Node.children] at mem; obtain ⟨rfl,_,rfl,_⟩ := mem; exact tag rfl
  | _ => simp [Node.children] at mem

private theorem groupRow (p : Retained c .ParenthesizedExpression (.production .ParenthesizedExpression ts ρ xs)) :
    Row c [.word [40],.call .Expression [.on .In,.pass .Yield,.pass .Await],.word [41]] xs := by
  generalize e : Node.production .ParenthesizedExpression ts ρ xs = x at p
  cases p with
  | make lic step mask =>
    obtain ⟨row,m,fit⟩ := layout rfl lic
    change row ∈ [[Atom.word [40],.call .Expression [.on .In,.pass .Yield,.pass .Await],.word [41]]] at m
    simp only [List.mem_singleton] at m
    subst row
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at e
      cases e
      exact project fit (Ecma262.Grammar.RefinesChildren.refl _ _) _
    | production below =>
      rw [LegacyAudit.production] at e
      cases e
      exact project fit below _
    | assignment _ _ use => simp [Supplemental.assignmentContext] at use

theorem input_child (p : Input ctx k x) (m : k ∈ kinds) {y : Node}
    (mem : y ∈ x.children) (generated : Retained ctx.grammar j y) : Input ctx j y := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  refine ⟨generated,p.valid.child mem ?_⟩
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  intro rest
  rcases m with rfl|rfl <;> cases ctx.cfg.strict <;> cases y <;> rfl

theorem group (p : Input ctx .ParenthesizedExpression x) :
    ∃ ts ρ l us σ ys r,
      x = .production .ParenthesizedExpression ts ρ
        [.terminal l,.production .Expression us σ ys,.terminal r] ∧
      spelling l = [40] ∧ spelling r = [41] ∧
      Input ctx .Expression (.production .Expression us σ ys) := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  cases groupRow p.generated with
  | word l more =>
    cases more with
    | call sub tail =>
      cases tail with
      | word r last =>
        cases last
        exact ⟨_,_,_,_,_,_,_,rfl,l,r,input_child p (by decide) (.tail _ (.head _)) sub⟩

end Ecma262.Runtime.ExpressionCoverage.Primary
