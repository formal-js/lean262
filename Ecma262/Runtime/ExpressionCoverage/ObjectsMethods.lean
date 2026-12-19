module

public import Ecma262.Runtime.ExpressionCoverage.ObjectsProperty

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

open MethodDefinitionAudit (Definition Operands Parts Layout)
variable {core : Node} {mk : MethodDefinitionAudit.Kind} {ps : Parts}

theorem method_form (p : Retained c .MethodDefinition x) : MethodDefinitionAudit.Form x := by
  cases p with
  | make lic step mask =>
    obtain ⟨r,rule,_,_,deriv,rfl⟩ := lic
    exact (MethodDefinitionAudit.method_generated rule deriv _).restore step mask

theorem called (row : Row c atoms xs) (mem : Node.production j ts ρ ys ∈ xs) :
    Retained c j (.production j ts ρ ys) := StatementAudit.Bindings.Row.mem_retained row mem

def methodInner := [NT.ClassElementName,.GeneratorMethod,.AsyncMethod,.AsyncGeneratorMethod]

theorem method_sub (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ methodSymbols)
    (mem : Node.production j us σ ys ∈ xs) (ok : j ∈ methodInner) :
    Input ctx j (.production j us σ ys) := by
  obtain ⟨_,_,row⟩ := grammar p (List.mem_append_right _ m)
  refine ⟨called row mem,p.valid.child mem ?_⟩
  intro rest
  simp only [methodSymbols,methodInner,List.mem_cons,List.not_mem_nil,or_false] at m ok
  rcases m with rfl|rfl|rfl|rfl <;> rcases ok with rfl|rfl|rfl|rfl <;>
    generalize ctx.cfg.strict = strict <;> cases strict <;> rfl

theorem method_key (p : Input ctx .MethodDefinition x) (loc : Within top x)
    (shape : Definition mk x core ps) : Input ctx .ClassElementName ps.key ∧ Within top ps.key := by
  cases shape with
  | direct flat layout =>
    cases layout <;> try contradiction
    · exact ⟨method_sub p (by decide) (.head _) (by decide),(loc.child (.head _)).position⟩
    all_goals exact ⟨method_sub p (by decide) (.tail _ (.head _)) (by decide),
      (loc.child (.tail _ (.head _))).position⟩
  | wrapped nested layout =>
    cases layout <;> try contradiction
    all_goals
      have inner := method_sub p (by decide) (.head _) (by decide)
      have seen := (loc.child (.head _)).position
      first
      | exact ⟨method_sub inner (by decide) (.tail _ (.head _)) (by decide),
          (seen.child (.tail _ (.head _))).position⟩
      | exact ⟨method_sub inner (by decide) (.tail _ (.tail _ (.head _))) (by decide),
          (seen.child (.tail _ (.tail _ (.head _)))).position⟩


theorem public_key (p : Input ctx .ClassElementName x) (pos : Within top x)
    (noPrivate : ((Classes.child x .PrivateIdentifier).bind identifierStringValue).toList.isEmpty = true)
    (ready : Ready ctx top) (path : List Nat) :
    ∃ name, Gives ctx path x (ClassAudit.keyPart (.property name)) := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := grammar p (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | call gen last =>
      cases last
      have input := sub p (by decide) (.head _) gen
      obtain ⟨key,ok,_⟩ := property input (pos.child (.head _)).position ready path
      exact ⟨key,(ClassAudit.compile_key _).trans ok⟩
  · cases h with
    | token last =>
      cases last
      have privateOk := (valid_sub p (by decide) (.head _)).here.2
      obtain ⟨name,spelling⟩ := (MethodDefinitionAudit.token_success _ _ _ _ _).mp privateOk
      simp [Classes.child,Node.children,Node.symbol,spelling] at noPrivate

theorem method_entry (p : Input ctx .PropertyDefinition
    (.production .PropertyDefinition ts ρ [.production .MethodDefinition us σ ys]))
    (pos : Within top (.production .PropertyDefinition ts ρ [.production .MethodDefinition us σ ys]))
    (gen : Retained ctx.grammar .MethodDefinition (.production .MethodDefinition us σ ys))
    (ready : Ready ctx top) (path : List Nat) :
    ∃ d, Gives ctx path (.production .PropertyDefinition ts ρ [.production .MethodDefinition us σ ys])
      (itemPart d) ∧ Entry ctx.realm
        (.production .PropertyDefinition ts ρ [.production .MethodDefinition us σ ys]) d := by
  let x := Node.production .MethodDefinition us σ ys
  let n := Node.production .PropertyDefinition ts ρ [x]
  have checked := p.valid.here.2
  have mode : StrictMode.mode ctx.cfg.strict n = ctx.cfg.strict := by cases ctx.cfg.strict <;> rfl
  rw [mode] at checked
  have allowed : classHasDirectSuper x = false ∧ (privateBoundIdentifiers x).isEmpty = true := by
    rw [ObjectLiteralAudit.method_check] at checked
    split at checked
    · contradiction
    · rename_i h
      simpa [x] using h
  have input := sub p (by decide) (.head _) gen
  have here := pos.child (.head _)
  obtain ⟨k,core,ps,shape,ops⟩ := method_form gen
  obtain ⟨keyInput,keyPos⟩ := method_key input here.position shape
  have publicName := allowed.2
  rw [shape.privateNames] at publicName
  obtain ⟨key,built⟩ := public_key keyInput keyPos publicName ready (2::0::path)
  obtain ⟨program,body⟩ := ready.method _ here input allowed.1 allowed.2 k core ps shape ops (0::path)
  have args : MethodDefinitionAudit.Inputs ctx.realm ctx.opts ctx.cfg (0::path) k ps
      (.property key) program :=
    ⟨built,body.params,body.body,body.lexical,body.labels,body.clean⟩
  refine ⟨_,(shape.object (δ := ecmaDispatch ctx.realm ctx.opts) ops args body.check checked).1,?_⟩
  cases k <;> first | exact .method | exact .generator

end Ecma262.Runtime.ExpressionCoverage.Objects
