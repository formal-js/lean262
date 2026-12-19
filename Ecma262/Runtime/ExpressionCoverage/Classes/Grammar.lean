module

public import Ecma262.Runtime.ExpressionCoverage.Descent
public import Ecma262.Runtime.ExpressionCoverage.Functions.Binding
public import Ecma262.Runtime.StatementAudit.Classes

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit (Called)
open StatementAudit.Bindings (Retained Row)
open StrictMode AnnexC

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {c : Config} {k j : NT} {x y n : Node} {xs ys : List Node}
    {ts us : Stream} {ρ σ : Env} {path : List Nat}

def strict (ctx : Context) := {ctx with cfg := {ctx.cfg with strict := true}}

theorem called (ret : Retained c k x) : Called c x := by
  cases ret with | make lic step mask => exact .mk lic step mask

theorem retained (p : Called c (.production k ts ρ xs)) :
    Retained c k (.production k ts ρ xs) := by
  generalize eq : Node.production k ts ρ xs = y at p
  cases p with
  | @mk j env _ _ _ _ lic step mask =>
    have tag : k = j := by cases step <;> cases eq <;> rfl
    subst j
    exact .make lic step mask

/-- For the root and element alternatives, project the original spellings
as well as the retained calls. In particular the singleton terminal
alternative of ClassElement is exactly a semicolon. -/
theorem row (p : Retained c k (.production k ts ρ xs))
    (kind : k = .ClassExpression ∨ k = .ClassElement) : ∃ r ∈ rows c k, Row c r xs := by
  generalize eq : Node.production k ts ρ xs = y at p
  cases p with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k := by rcases kind with rfl|rfl <;> rfl
    obtain ⟨r,mem,f⟩ := layout syn lic
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨r,mem,StatementAudit.Bindings.project f (StatementAudit.unchanged _) _⟩
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact ⟨r,mem,StatementAudit.Bindings.project f below _⟩
    | assignment _ _ context =>
      rcases kind with rfl|rfl <;> simp [Supplemental.assignmentContext] at context
    | _ => contradiction

theorem layout (p : Input ctx .ClassExpression (.production .ClassExpression ts ρ xs)) :
    let args := [Argument.pass .Yield,.pass .Await]
    Row ctx.grammar [.word [99,108,97,115,115],.call .ClassTail args] xs ∨
      Row ctx.grammar [.word [99,108,97,115,115],.call .BindingIdentifier args,
        .call .ClassTail args] xs := by
  obtain ⟨r,mem,h⟩ := row p.generated (.inl rfl)
  change r ∈ [_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact .inl h
  · exact .inr h

theorem strict_child (p : Input ctx .ClassExpression (.production .ClassExpression ts ρ xs))
    (m : x ∈ xs) : Valid (strict ctx) x := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp m
  refine ⟨complete_child p.valid.complete m,?_⟩
  intro path y b pos whereIs
  have parent := p.valid.every (i::path) y b (by simp [occurrence,Node.children,hi,pos])
  apply parent
  simp only [atPath,Node.children,hi]
  cases h : ctx.cfg.strict <;> exact whereIs

/-- The strict configuration starts at the class itself, including its
optional binding. It retains the surrounding module and Annex B flags. -/
theorem name (p : Input ctx .ClassExpression (.production .ClassExpression ts ρ xs))
    (m : Node.production .BindingIdentifier us σ ys ∈ xs) (path : List Nat) :
    ∃ id, identifierStringValue (.production .BindingIdentifier us σ ys) = some id ∧
      DeclarationAudit.compile ctx.realm ctx.opts (strict ctx).cfg path
        (.production .BindingIdentifier us σ ys) = .ok (.name id) := by
  obtain ⟨check,id,decoded⟩ := bindingChecks (strict_child p m).here.2
  exact ⟨id,decoded,DeclarationAudit.compile_id check check decoded⟩

/-- Paths start at this class's own tail. In particular they cannot pass
through an element into an inner class in a method, computed key, field
initializer or static block. -/
def Direct (root x : Node) :=
  ∃ t ∈ root.children, t.symbol = some .ClassTail ∧ ∃ path, StatementAudit.Classes.Route t [] x path

structure Site (ctx : Context) (root x : Node) : Prop where
  generated : Called ctx.grammar x
  valid : Valid (strict ctx) x
  loc : Below root x
  direct : Direct root x

theorem site (p : Input ctx .ClassExpression (.production .ClassExpression ts ρ xs))
    (m : x ∈ xs) (gen : Retained ctx.grammar .ClassTail x) :
    Site ctx (.production .ClassExpression ts ρ xs) x := by
  have ok := strict_child p m
  have shape : Input (strict ctx) .ClassTail x := ⟨gen,ok⟩
  obtain ⟨_,_,_,rfl⟩ := shape.shape
  exact ⟨called gen,ok,child m,_,m,rfl,[],.self⟩

theorem Site.child (s : Site ctx n (.production k ts ρ xs)) (m : y ∈ xs)
    (gen : Called ctx.grammar y) (wrapper : k ∈ StatementAudit.Classes.levels := by decide) :
    Site ctx n y := by
  obtain ⟨t,slot,tag,path,route⟩ := s.direct
  obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp m
  exact ⟨gen,s.valid.child m (fun _ => rfl),s.loc.position.child m,
    t,slot,tag,i::path,.child route (.tail _ wrapper) index⟩

theorem Site.input (s : Site ctx n (.production k ts ρ xs)) :
    Input (strict ctx) k (.production k ts ρ xs) :=
  ⟨retained s.generated,s.valid⟩

def memberKinds := StatementAudit.Classes.elementKinds

def Heritage (ctx : Context) (root : Node) :=
  ∀ h, Below root h → h.symbol = some .ClassHeritage → Direct root h →
    ∀ x ∈ h.children, Below root x → Input (strict ctx) .LeftHandSideExpression x →
      Typed (strict ctx) x

/-- The obligations at a class boundary concern only proper descendants.
The enclosing heritage and element are included so that an absent clause
can be discharged without inspecting the contents of nested functions. -/
structure Children (ctx : Context) (root : Node) : Prop where
  heritage : Heritage ctx root
  member : ∀ e, Below root e → e.symbol = some .ClassElement → Direct root e →
    ∀ x ∈ e.children, Below root x → ∀ k ∈ memberKinds, Input (strict ctx) k x →
      ∀ path, ∃ m, LoopAudit.compile ctx.realm ctx.opts x path (strict ctx).cfg false = .ok (.member m)

def Checked (ctx : Context) (root : Node) :=
  ∀ ts ρ xs, Node.production .ClassTail ts ρ xs ∈ root.children →
    Called ctx.grammar (.production .ClassTail ts ρ xs) →
    validClassTail (.production .ClassTail ts ρ xs) = true

structure Ready (ctx : Context) (root : Node) : Prop extends Children ctx root where
  checked : Checked ctx root

end Ecma262.Runtime.ExpressionCoverage.Classes
