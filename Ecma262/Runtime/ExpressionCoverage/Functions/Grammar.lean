module

public import Ecma262.Runtime.ExpressionCoverage.Typed
public import Ecma262.Runtime.StatementAudit.Hoistable

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Functions
open Grammar ASI SourceAgreement.Localization Layouts ParameterAudit
open StatementAudit.Bindings (Retained)
open SourceCode ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {k : NT} {x y n : Node} {xs ys : List Node} {ts : Grammar.Stream}
  {ρ : Env} {c cfg : Config} {r : Realm} {opts : Options} {src : Source} {path : List Nat}

def kinds := [NT.FunctionExpression,.AsyncFunctionExpression,
  .GeneratorExpression,.AsyncGeneratorExpression]

def goal (a g : Bool) :=
  if g then (GeneratorDefinitionAudit.Kind.mk a false).goal
  else if a then NT.AsyncFunctionExpression else NT.FunctionExpression

/-- The optional binding is internal to the expression. Each nonordinary
body has an additional production enclosing FunctionBody. -/
structure Form where
  async : Bool
  generator : Bool
  span : Grammar.Stream
  env : Env
  start : Grammar.Stream
  keyword : Token
  star : Grammar.Stream
  binding : Option Frame
  left : Token
  params : Frame
  right : Token
  openBrace : Token
  wrapper : Grammar.Stream
  context : Env
  code : Frame
  closeBrace : Token

namespace Form
def kind (d : Form) := goal d.async d.generator
def name (d : Form) := d.binding.map (·.node .BindingIdentifier)
def parameters (d : Form) := d.params.node .FormalParameters
def block (d : Form) := d.code.node .FunctionBody
def bodyFrame (d : Form) : Frame :=
  if d.async || d.generator then ⟨d.wrapper,d.context,[d.block]⟩ else d.code
def body (d : Form) := d.bodyFrame.node (if d.generator then
    (GeneratorDefinitionAudit.Kind.mk d.async false).body
  else if d.async then .AsyncFunctionBody else .FunctionBody)
def args (d : Form) : List Node :=
  (if d.async then [.terminal d.start] else []) ++ [.terminal [d.keyword]] ++
  (if d.generator then [.terminal d.star] else []) ++ d.name.toList ++
  [.terminal [d.left],d.parameters,.terminal [d.right],.terminal [d.openBrace],
    d.body,.terminal [d.closeBrace]]
def node (d : Form) := Node.production d.kind d.span d.env d.args
def Good (d : Form) : Prop :=
  Layout .FormalParameters d.params ∧ d.params.env .Yield = d.generator ∧ d.params.env .Await = d.async ∧
    d.code.env .Yield = d.generator ∧ d.code.env .Await = d.async ∧
    ∀ id, d.binding = some id → id.env .Yield = d.generator ∧ id.env .Await = d.async
end Form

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

def levels := kinds ++ [NT.AsyncFunctionBody,.GeneratorBody,.AsyncGeneratorBody]

private theorem grammar (ret : Retained c k (.production k ts ρ xs)) (m : k ∈ levels) :
    ∃ row ∈ rows c k, Row c ρ row xs := by
  simp only [levels,kinds,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  generalize eq : Node.production k ts ρ xs = x at ret
  cases ret with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k := by
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨row,mem,f⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,project f (StatementAudit.unchanged _) _⟩
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨_,mem,project f below _⟩
    | assignment _ _ context =>
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => contradiction

theorem formals (ret : Retained c .FormalParameters (.production .FormalParameters ts ρ xs)) :
    Layout .FormalParameters ⟨ts,ρ,xs⟩ := by
  generalize eq : Node.production .FormalParameters ts ρ xs = x at ret
  cases ret with
  | make lic step mask =>
    obtain ⟨rule,mem,_,_,p,rfl⟩ := lic
    obtain ⟨⟨_,_,_⟩,eq',lay⟩ := (ParameterAudit.formals mem p _).restore step mask
    rw [←eq] at eq'
    cases eq'
    exact lay

theorem shape (p : Input ctx k x) (m : k ∈ kinds) :
    ∃ d : Form, x = d.node ∧ d.Good := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  obtain ⟨row,mem,h⟩ := grammar p.generated (List.mem_append_left _ m)
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  all_goals
    change row ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
  · cases h with | word h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    refine ⟨⟨false,false,_,_,[],_,[],none,_,⟨_,_,_⟩,_,_,[],ρ,⟨_,_,_⟩,_⟩,rfl,
      formals params,rfl,rfl,rfl,rfl,?_⟩
    intro f eq; contradiction
  · cases h with | word h =>
    cases h with | call _ h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    refine ⟨⟨false,false,_,_,[],_,[],some ⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,[],ρ,⟨_,_,_⟩,_⟩,rfl,
      formals params,rfl,rfl,rfl,rfl,?_⟩
    intro f eq; cases eq; exact ⟨rfl,rfl⟩
  · cases h with | word h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    obtain ⟨_,mem,h⟩ := grammar body (by decide)
    change _ ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    cases h with | call _ h =>
    cases h
    refine ⟨⟨true,false,_,_,_,_,[],none,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
      formals params,rfl,rfl,rfl,rfl,?_⟩
    intro f eq; contradiction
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
    obtain ⟨_,mem,h⟩ := grammar body (by decide)
    change _ ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    cases h with | call _ h =>
    cases h
    refine ⟨⟨true,false,_,_,_,_,[],some ⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
      formals params,rfl,rfl,rfl,rfl,?_⟩
    intro f eq; cases eq; exact ⟨rfl,rfl⟩
  · cases h with | word h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call params h =>
    cases h with | word h =>
    cases h with | word h =>
    cases h with | call body h =>
    cases h with | word h =>
    cases h
    obtain ⟨_,mem,h⟩ := grammar body (by decide)
    change _ ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    cases h with | call _ h =>
    cases h
    refine ⟨⟨false,true,_,_,[],_,_,none,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
      formals params,rfl,rfl,rfl,rfl,?_⟩
    intro f eq; contradiction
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
    obtain ⟨_,mem,h⟩ := grammar body (by decide)
    change _ ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    cases h with | call _ h =>
    cases h
    refine ⟨⟨false,true,_,_,[],_,_,some ⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
      formals params,rfl,rfl,rfl,rfl,?_⟩
    intro f eq; cases eq; exact ⟨rfl,rfl⟩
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
    obtain ⟨_,mem,h⟩ := grammar body (by decide)
    change _ ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    cases h with | call _ h =>
    cases h
    refine ⟨⟨true,true,_,_,_,_,_,none,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
      formals params,rfl,rfl,rfl,rfl,?_⟩
    intro f eq; contradiction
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
    obtain ⟨_,mem,h⟩ := grammar body (by decide)
    change _ ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    cases h with | call _ h =>
    cases h
    refine ⟨⟨true,true,_,_,_,_,_,some ⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
      formals params,rfl,rfl,rfl,rfl,?_⟩
    intro f eq; cases eq; exact ⟨rfl,rfl⟩

end Ecma262.Runtime.ExpressionCoverage.Functions
