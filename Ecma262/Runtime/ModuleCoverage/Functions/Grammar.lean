module

public import Ecma262.Runtime.ModuleCoverage.Expressions.Input
public import Ecma262.Runtime.StatementAudit.Hoistable.Returns

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Functions
open Grammar ASI SourceAgreement.Localization Layouts ParameterAudit
open StatementAudit.Bindings (Retained)
open SourceCode ScriptSyntax ExpressionCoverage
open ExpressionCoverage.Functions (Form)
open StatementAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {k : NT} {x y n : Node} {xs ys : List Node} {ts : Grammar.Stream}
  {ρ : Env} {c cfg : Config} {r : Realm} {opts : Options} {src : Source} {path : List Nat}

/-- Share storage for the eight operand layouts with function expressions.
The production itself is a declaration. Its optional name inherits Yield
and Await from its environment, independently of the function body. -/
def decl (d : Form) := Node.production (Hoistable.goal d.async d.generator) d.span d.env d.args

structure LayoutOK (d : Form) : Prop where
  params : Layout .FormalParameters d.params
  unnamed : d.binding = none → d.env .Default = true

private inductive Row (c : Config) (ρ : Env) : List Atom → List Node → Prop
  | nil : Row c ρ [] []
  | word {t : Token} (more : Row c ρ row tailNodes) : Row c ρ (.word w :: row) (.terminal [t] :: tailNodes)
  | token (more : Row c ρ row tailNodes) : Row c ρ (.token tk args :: row) (.token tk t sub :: tailNodes)
  | call {nt : NT} {ts : Grammar.Stream}
      (sub : Retained c nt (.production nt ts (bindArgs c ρ args) children))
      (more : Row c ρ row tailNodes) :
      Row c ρ (.call nt args :: row) (.production nt ts (bindArgs c ρ args) children :: tailNodes)

private theorem project (fit : Fits c ρ row xs) (refine : RefinesChildren c xs ys) (mask : List Bool) :
    Row c ρ row (LegacyAudit.restored mask ys) := by
  induction fit generalizing mask ys with
  | done => cases refine; exact .nil
  | word t _ ih =>
    cases refine with
    | cons h more => cases h; exact .word (ih more _)
  | token _ ih =>
    cases refine with
    | cons h more => cases h; exact .token (ih more _)
  | call _ lic _ ih =>
    cases refine with
    | cons h more =>
      have child := Retained.make lic h mask
      cases h <;> rw [LegacyAudit.production] at child <;>
        simp only [LegacyAudit.restored,LegacyAudit.production] <;> exact .call child (ih more _)

private def levels := Hoistable.kinds ++ [NT.AsyncFunctionBody,.GeneratorBody,.AsyncGeneratorBody]

private theorem grammar (ret : Retained c k (.production k ts ρ xs)) (m : k ∈ levels) :
    ∃ rule ∈ productions c k, (∀ p b, (p,b) ∈ rule.conditions → ρ p = b) ∧
      ∃ row ∈ forms rule.rhs, Row c ρ row xs := by
  simp only [levels,Hoistable.kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  generalize eq : Node.production k ts ρ xs = x at ret
  cases ret with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k := by
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨rule,mem,en,_,der,forest⟩ := lic
    obtain ⟨row,matchRow,f⟩ := fits der (Bool.and_eq_true_iff.mp (LexicalAudit.syntax_rule syn mem)).1
    rw [forest] at f
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,en,_,matchRow,project f (StatementAudit.unchanged _) _⟩
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,en,_,matchRow,project f below _⟩
    | assignment _ _ context =>
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => contradiction


/-- Carry the production guard through supplemental refinement and ASI.
In particular the anonymous alternative is derived from an enabled rule. -/
theorem shape (p : Input ctx k x) (m : k ∈ Hoistable.kinds) :
    ∃ d : Form, x = decl d ∧ LayoutOK d := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  obtain ⟨rule,mem,en,row,one,h⟩ := grammar p.generated (List.mem_append_left _ m)
  simp only [Hoistable.kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  all_goals
    change rule ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    all_goals
      change row ∈ [_] at one
      obtain rfl := List.mem_singleton.mp one
  · cases h with | word h =>
    cases h with | call _ h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    refine ⟨⟨false,false,_,_,[],_,[],some ⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,[],ρ,⟨_,_,_⟩,_⟩,rfl,Ecma262.Runtime.ExpressionCoverage.Functions.formals params,?_⟩
    intro h; contradiction
  · cases h with | word h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    refine ⟨⟨false,false,_,_,[],_,[],none,_,⟨_,_,_⟩,_,_,[],ρ,⟨_,_,_⟩,_⟩,rfl,Ecma262.Runtime.ExpressionCoverage.Functions.formals params,?_⟩
    exact fun _ => en .Default true (.head _)
  · cases h with | word h =>
    cases h with | word h =>
    cases h with | call _ h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    obtain ⟨r,mem,_,slots,only,h⟩ := grammar body (by decide)
    change r ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    change slots ∈ [_] at only
    obtain rfl := List.mem_singleton.mp only
    cases h with | call _ h =>
    cases h
    refine ⟨⟨true,false,_,_,_,_,[],some ⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,Ecma262.Runtime.ExpressionCoverage.Functions.formals params,?_⟩
    intro h; contradiction
  · cases h with | word h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    obtain ⟨r,mem,_,slots,only,h⟩ := grammar body (by decide)
    change r ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    change slots ∈ [_] at only
    obtain rfl := List.mem_singleton.mp only
    cases h with | call _ h =>
    cases h
    refine ⟨⟨true,false,_,_,_,_,[],none,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,Ecma262.Runtime.ExpressionCoverage.Functions.formals params,?_⟩
    exact fun _ => en .Default true (.head _)
  · cases h with | word h =>
    cases h with | word h =>
    cases h with | call _ h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    obtain ⟨r,mem,_,slots,only,h⟩ := grammar body (by decide)
    change r ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    change slots ∈ [_] at only
    obtain rfl := List.mem_singleton.mp only
    cases h with | call _ h =>
    cases h
    refine ⟨⟨false,true,_,_,[],_,_,some ⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,Ecma262.Runtime.ExpressionCoverage.Functions.formals params,?_⟩
    intro h; contradiction
  · cases h with | word h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    obtain ⟨r,mem,_,slots,only,h⟩ := grammar body (by decide)
    change r ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    change slots ∈ [_] at only
    obtain rfl := List.mem_singleton.mp only
    cases h with | call _ h =>
    cases h
    refine ⟨⟨false,true,_,_,[],_,_,none,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,Ecma262.Runtime.ExpressionCoverage.Functions.formals params,?_⟩
    exact fun _ => en .Default true (.head _)
  · cases h with | word h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call _ h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    obtain ⟨r,mem,_,slots,only,h⟩ := grammar body (by decide)
    change r ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    change slots ∈ [_] at only
    obtain rfl := List.mem_singleton.mp only
    cases h with | call _ h =>
    cases h
    refine ⟨⟨true,true,_,_,_,_,_,some ⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,Ecma262.Runtime.ExpressionCoverage.Functions.formals params,?_⟩
    intro h; contradiction
  · cases h with | word h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    obtain ⟨r,mem,_,slots,only,h⟩ := grammar body (by decide)
    change r ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    change slots ∈ [_] at only
    obtain rfl := List.mem_singleton.mp only
    cases h with | call _ h =>
    cases h
    refine ⟨⟨true,true,_,_,_,_,_,none,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,Ecma262.Runtime.ExpressionCoverage.Functions.formals params,?_⟩
    exact fun _ => en .Default true (.head _)

end Ecma262.Runtime.ModuleCoverage.Functions
