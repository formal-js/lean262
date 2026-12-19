module

public import Ecma262.Runtime.GeneratorDefinitionAudit.Grammar
public import Ecma262.Runtime.Script

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.GeneratorDefinitionAudit
open Grammar ScriptSyntax
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {node : Node} {k : Kind} {p : Parts}

theorem Layout.extract (layout : Layout k node p) :
    GeneratorDefinition.ofNode node = .ok (p.generator k) := by
  cases layout with
  | named nodes id ps result =>
    rcases k with ⟨_|_,_|_⟩ <;>
      simp only [GeneratorDefinition.ofNode,Kind.goal,nodes,Kind.body,↓reduceIte,
        Bool.false_eq_true] at * <;>
      simp [GeneratorDefinition.isMethod,GeneratorDefinition.binding,id,ps,result,
        Parts.generator,Kind.form] <;> rfl
  | unnamed nodes ps result allowed =>
    rcases k with ⟨_|_,_|_⟩ <;>
      simp only [GeneratorDefinition.ofNode,Kind.goal,nodes,Kind.body,↓reduceIte,
        Bool.false_eq_true] at * <;>
      simp [GeneratorDefinition.isMethod,GeneratorDefinition.binding,ps,result,allowed,
        Parts.generator,Kind.form] <;> rfl

theorem Layout.tag (layout : Layout k node p) :
    GeneratorDefinition.isGenerator node = true ∧ node.symbol = some k.goal := by
  cases layout <;> rcases k with ⟨_|_,_|_⟩ <;> exact ⟨rfl,rfl⟩

theorem Layout.nodes (layout : Layout k node p) :
    node.children.filter (·.symbol.isSome) = p.binding.toList ++ [p.params,p.body] := by
  cases layout <;> assumption

private theorem operands (xs : List Node) (step : Node → List α → α) :
    ((xs.zip (Node.foldChildren step xs)).filter (·.1.symbol.isSome)).map Prod.snd =
      (xs.filter (·.symbol.isSome)).map (Node.fold step) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : x.symbol <;>
      simp only [Node.foldChildren,List.zip_cons_cons,List.filter_cons,e,Option.isSome_none,
        Option.isSome_some,Bool.false_eq_true,ite_true,ite_false,List.map_cons,ih]

theorem Layout.inputs (layout : Layout k node p) (r : Realm) (opts : Options) :
    (((node.children.zip (Node.foldChildren (compileNode r opts) node.children)).filter
      (·.1.symbol.isSome)).map Prod.snd).reverse =
      p.body.fold (compileNode r opts) :: p.params.fold (compileNode r opts) ::
        (p.binding.toList.map (Node.fold (compileNode r opts))).reverse := by
  rw [operands,layout.nodes]
  simp

theorem Layout.compileNode (layout : Layout k node p) (r : Realm) (opts : Options)
    (path : List Nat) (cfg : Config) (tail : Bool) :
    node.fold (ScriptSyntax.compileNode r opts) path cfg tail =
      generatorPiece path cfg node (Node.foldChildren (ScriptSyntax.compileNode r opts) node.children) := by
  cases layout <;> rcases k with ⟨_|_,_|_⟩ <;> rfl

def Parts.inner (p : Parts) (cfg : Config) :=
  {cfg with strict := hasUseStrictDirective p.body || cfg.strict}

def Parts.syntaxTree (p : Parts) (k : Kind) (cfg : Config) (node : Node) (path : List Nat) :
    OrdinaryFunctionSyntax :=
  ⟨sourceText node.span,p.params,p.body,(p.inner cfg).strict,k.asynchronous,path,
    .ofConfig (p.inner cfg)⟩

def Parts.name (p : Parts) := p.binding.bind identifierStringValue

theorem binding (p : Parts) (k : Kind) : (p.generator k).binding = p.binding := by
  cases h : k.declaration <;> simp [Parts.generator,Kind.form,h,GeneratorDefinition.binding]

theorem standalone (p : Parts) (k : Kind) : (p.generator k).isMethod = false := by
  cases h : k.declaration <;> simp [Parts.generator,Kind.form,h,GeneratorDefinition.isMethod]

end Ecma262.Runtime.GeneratorDefinitionAudit
