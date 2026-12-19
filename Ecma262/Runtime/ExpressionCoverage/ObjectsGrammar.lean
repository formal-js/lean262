module

public import Ecma262.Runtime.ExpressionCoverage.Typed
public import Ecma262.Runtime.ExpressionCoverage.Descent
public import Ecma262.Runtime.MethodDefinitionAudit

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Objects
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization.Layouts
open StatementAudit.Bindings (Retained Row)
open ObjectLiteralAudit (Origin Entry SourceList symbols Build namePart itemPart listPart)
open LiteralObjects

set_option maxRecDepth 12288
set_option maxHeartbeats 2200000

variable {c : Config} {ctx : Context} {k j : NT} {x y z top : Node} {xs ys : List Node}
    {ts us a b w : Stream} {ρ σ : Env} {path : List Nat} {tail : Bool} {e : Syntax.Expr}
    {d : IR.Property} {ds : List IR.Property} {name : IR.PropName}

def methodSymbols := [NT.MethodDefinition,.GeneratorMethod,.AsyncMethod,.AsyncGeneratorMethod]
def levels := symbols ++ [.ClassElementName] ++ methodSymbols

theorem grammar (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ levels) :
    ∃ atoms ∈ rows ctx.grammar k, Row ctx.grammar atoms xs := by
  have h := p.generated
  generalize eq : Node.production k ts ρ xs = x at h
  cases h with
  | make lic step mask =>
    have syn : LexicalAudit.syntactic k := by
      simp only [levels,symbols,methodSymbols,List.cons_append,List.nil_append,List.mem_cons,
        List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨row,mem,f⟩ := layout syn lic
    refine ⟨_,mem,?_⟩
    cases step with
    | unchanged => rw [LegacyAudit.production] at eq;cases eq
                   exact StatementAudit.Bindings.project f (StatementAudit.unchanged _) _
    | production below => rw [LegacyAudit.production] at eq;cases eq
                          exact StatementAudit.Bindings.project f below _
    | assignment _ _ context =>
      simp only [levels,symbols,methodSymbols,List.cons_append,List.nil_append,List.mem_cons,
        List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [Supplemental.assignmentContext] at context
    | _ => contradiction

theorem valid_sub (p : Input ctx k (.production k ts ρ xs))
    (m : k ∈ .ClassElementName :: symbols) (mem : x ∈ xs) : Valid ctx x := by
  apply p.valid.child mem
  intro rest
  simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases x <;> generalize ctx.cfg.strict = q <;> cases q <;> rfl

theorem sub (p : Input ctx k (.production k ts ρ xs))
    (m : k ∈ .ClassElementName :: symbols) (mem : x ∈ xs)
    (generated : Retained ctx.grammar j x) : Input ctx j x :=
  ⟨generated,valid_sub p m mem⟩

open MethodDefinitionAudit in
/-- The method's public key, placement and direct-super checks are
handled at the object literal. Function-specific checks, parameter
translations and the function body's results are supplied here. -/
structure Body (ctx : Context) (core : Node) (k : MethodDefinitionAudit.Kind)
    (p : Parts) (path : List Nat) (program : ScriptBody) : Prop where
  check : SourceCode.checkFunction ctx.cfg core = .ok ()
  params : ParameterAudit.inputs ctx.realm ctx.opts (p.inner ctx.cfg k) (0::path) (p.params k)
  body : compile ctx.realm ctx.opts (p.code k) (1::path) (p.inner ctx.cfg k)
    (Tail.functionRoot (p.inner ctx.cfg k).strict (p.code k)) = .ok (.body program)
  lexical : lexicallyDeclaredNames (p.code k) = .ok (program.lexical.map LexicalName.name)
  labels : validLabelsFor (p.inner ctx.cfg k) (p.code k) = true
  clean : (program.freeBreak || program.freeContinue || !program.namesValid) = false

open MethodDefinitionAudit in
def Method (ctx : Context) (x : Node) :=
  ∀ k core p, Definition k x core p → Operands k p → ∀ path, ∃ program, Body ctx core k p path program

structure Ready (ctx : Context) (top : Node) : Prop where
  expr : ∀ y, Below top y → Input ctx .AssignmentExpression y → Typed ctx y
  method : ∀ y, Below top y → Input ctx .MethodDefinition y →
    classHasDirectSuper y = false → (privateBoundIdentifiers y).isEmpty = true → Method ctx y

end Ecma262.Runtime.ExpressionCoverage.Objects
