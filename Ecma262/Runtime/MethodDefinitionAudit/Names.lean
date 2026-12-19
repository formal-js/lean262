module

public import Ecma262.Runtime.MethodDefinitionAudit.Compiler
public import Ecma262.Runtime.OptionalAudit.Translation

@[expose] public section

namespace Ecma262.Runtime.MethodDefinitionAudit
open Grammar ScriptSyntax
open LiteralObjects
open LoopAudit (compile pieces)
open ObjectLiteralAudit (namePart)
set_option maxRecDepth 12288
set_option maxHeartbeats 2100000

variable {r : Realm} {cfg : Config} {opts : Options} {path : List Nat}
    {ts keySpan propSpan : Stream} {ρ σ τ : Env} {tree : OrdinaryFunctionSyntax}
    {tail : Bool} {name : IR.MethodKey} {k : Kind} {node : Node}

theorem private_name {id : JSString} (spell : identifierStringValue (.token .PrivateIdentifier tok kids) = some id) :
    compile r opts (.production .ClassElementName ts ρ [.token .PrivateIdentifier tok kids])
      path cfg tail = .ok (ClassAudit.keyPart (.privateIdentifier id)) := by
  rw [ClassAudit.compile_key]
  exact OptionalAudit.private_name spell

theorem property_name {name : IR.PropName}
    (child : compile r opts inner (0::path) cfg false = .ok (namePart name)) :
    compile r opts (.production .ClassElementName keySpan σ [.production .PropertyName propSpan τ [inner]])
      path cfg tail = .ok (ClassAudit.keyPart (.property name)) := by
  rw [ClassAudit.compile_key]
  have found : pieces r opts .PropertyName [inner] path cfg false = .ok [namePart name] := by
    unfold compile at child
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
      Bool.false_and,Bool.and_false,child]
    rfl
  rw [ObjectLiteralAudit.compile_at _ (by decide) found]
  exact ObjectLiteralAudit.built .name

theorem computed_name (openBracket : spelling a = [91]) (closeBracket : spelling b = [93])
    (rhs : compile r opts expr (1::0::path) cfg false = .ok (.expr e)) :
    compile r opts (.production .ClassElementName keySpan σ [.production .PropertyName propSpan τ
      [.production .ComputedPropertyName ts ρ [.terminal a,expr,.terminal b]]]) path cfg tail =
      .ok (ClassAudit.keyPart (.property (.computed e.code))) := by
  apply property_name
  have found : pieces r opts .ComputedPropertyName [.terminal a,expr,.terminal b] (0::path) cfg false =
      .ok [.word [91],.expr e,.word [93]] := by
    rw [← openBracket,← closeBracket]
    unfold compile at rhs
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,Bool.false_and,Bool.and_false,rhs]
    rfl
  rw [ObjectLiteralAudit.compile_at _ (by decide) found]
  exact ObjectLiteralAudit.built .computed

/-- Public, non-computed names include decimal rendering choices. This
bridge reuses every literal-name construction in the object grammar. -/
theorem literal_name
    (args : pieces r opts .LiteralPropertyName ns (0::path) cfg false = .ok xs)
    (built : ObjectLiteralAudit.Build .LiteralPropertyName xs (.ok (namePart literal))) :
    compile r opts (.production .ClassElementName keySpan σ [.production .PropertyName propSpan τ
      [.production .LiteralPropertyName ts ρ ns]]) path cfg tail =
      .ok (ClassAudit.keyPart (.property literal)) := by
  apply property_name
  rw [ObjectLiteralAudit.compile_at _ (by decide) args]
  exact ObjectLiteralAudit.built built

theorem literal_method :
    literalMethod (k.member tree name) = ObjectLiteralAudit.methodResult k.family tree name := by
  cases k <;> cases name <;> try rfl
  all_goals cases hasDirectSuper tree.params tree.body <;> rfl

theorem object_property
    (member : compile r opts node (0::path) cfg false = .ok (.member (k.member tree name))) :
    compile r opts (.production .PropertyDefinition ts ρ [node]) path cfg false =
      ObjectLiteralAudit.methodResult k.family tree name := by
  have found : pieces r opts .PropertyDefinition [node] path cfg false =
      .ok [.member (k.member tree name)] := by
    unfold compile at member
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
      Bool.false_and,Bool.and_false,member]
    rfl
  rw [ObjectLiteralAudit.compile_at _ (by decide) found]
  cases k <;> first | exact ObjectLiteralAudit.built .method | exact ObjectLiteralAudit.built .generator

theorem class_element
    (member : compile r opts node (0::path) cfg false = .ok (.member (k.member tree name))) :
    compile r opts (.production .ClassElement ts ρ [node]) path cfg false =
      .ok (.elements [⟨.production .ClassElement ts ρ [node],k.member tree name⟩]) := by
  have found : pieces r opts .ClassElement [node] path cfg false =
      .ok [.member (k.member tree name)] := by
    unfold compile at member
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
      Bool.false_and,Bool.and_false,member]
    rfl
  rw [ClassAudit.compile_at .ClassElement (by decide) (by decide) trivial (cfg := cfg) found]
  exact ClassAudit.built .bare

theorem static_element (keyword : spelling w = [115,116,97,116,105,99])
    (member : compile r opts node (1::path) cfg false = .ok (.member (k.member tree name))) :
    compile r opts (.production .ClassElement ts ρ [.terminal w,node]) path cfg false =
      .ok (.elements [⟨.production .ClassElement ts ρ [.terminal w,node],k.member tree name⟩]) := by
  have found : pieces r opts .ClassElement [.terminal w,node] path cfg false =
      .ok [ClassAudit.st,.member (k.member tree name)] := by
    unfold compile at member
    unfold ClassAudit.st
    rw [← keyword]
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
      Bool.false_and,Bool.and_false,member]
    rfl
  rw [ClassAudit.compile_at .ClassElement (by decide) (by decide) trivial (cfg := cfg) found]
  exact ClassAudit.built .staticMethod

end Ecma262.Runtime.MethodDefinitionAudit
