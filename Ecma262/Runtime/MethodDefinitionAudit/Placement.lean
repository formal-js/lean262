module

public import Ecma262.Runtime.MethodDefinitionAudit.Names
public import Ecma262.Runtime.ObjectLiteralAudit.Source

@[expose] public section

namespace Ecma262.Runtime.MethodDefinitionAudit
open Grammar Grammar.Classes
open ScriptSyntax
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {k : Kind} {node core : Node} {p : Parts} {ts : Stream} {ρ : Env}

theorem Definition.production (d : Definition k node core p) :
    ∃ ts ρ ns, node = .production .MethodDefinition ts ρ ns := by
  cases d <;> rename_i nesting shape <;> cases shape <;> first | contradiction | exact ⟨_,_,_,rfl⟩

theorem Definition.privateNames (d : Definition k node core p) :
    privateBoundIdentifiers node = ((child p.key .PrivateIdentifier).bind identifierStringValue).toList := by
  obtain ⟨_,_,xs,rfl⟩ := d.production
  have key := d.properties.2.1
  simp only [privateBoundIdentifiers,Node.symbol,List.filterMap_cons,List.filterMap_nil,
    privateToken,key,Bind.bind,Option.bind]
  cases child p.key .PrivateIdentifier with
  | none => rfl
  | some t =>
    dsimp only
    cases identifierStringValue t <;> rfl

theorem Definition.object_check (d : Definition k node core p)
    (strict moduleGoal json : Bool) :
    ExpressionErrors.checkPrimary strict moduleGoal json
      (.production .PropertyDefinition ts ρ [node]) =
      if p.directSuper k || ((child p.key .PrivateIdentifier).bind identifierStringValue).isSome
      then .error .syntaxError else .ok () := by
  obtain ⟨a,σ,xs,rfl⟩ := d.production
  rw [ObjectLiteralAudit.method_check strict moduleGoal json a σ xs,d.super,d.privateNames]
  cases (child p.key .PrivateIdentifier).bind identifierStringValue <;> rfl

theorem token_success (tok : Token) (xs : List Node) (strict moduleGoal json : Bool) :
    ExpressionErrors.checkPrimary strict moduleGoal json (.token .PrivateIdentifier tok xs) = .ok () ↔
      ∃ name, identifierStringValue (.token .PrivateIdentifier tok xs) = some name := by
  unfold ExpressionErrors.checkPrimary identifierStringValue
  simp only [Bind.bind,Option.bind]
  cases identifierCodePoints (.token .PrivateIdentifier tok xs) with
  | none => simp
  | some ps =>
    dsimp only
    cases fromUnits (ps.flatMap UTF16.encode) <;> simp <;> rfl

def Kind.accessor : Kind → Option Classes.Accessor
  | .getter => some .getter
  | .setter => some .setter
  | _ => none

/-- The chain productions have no accessor kind, even when their name
is the literal "get" or "set". -/
theorem Definition.accessor (d : Definition k node core p)
    (method : child element .MethodDefinition = some node) :
    Classes.accessor element = k.accessor := by
  unfold Classes.accessor
  rw [method]
  cases d <;> rename_i nesting shape <;> cases shape <;> first | contradiction | rfl | skip
  all_goals
    rename_i kw
    simp only [Bind.bind,Option.bind,Node.children,ParameterAudit.Frame.node]
    rw [kw]; rfl

def permittedName (n : Node) : Bool :=
  match privateToken n with
  | none => true
  | some t => (identifierStringValue t).any (· != privateConstructor)

def classGuard (k : Kind) (p : Parts) (element : Node) : Bool :=
  permittedName element && !(isStatic element && named element prototypeName) &&
  (if !isStatic element && named element constructorName then decide (k = .ordinary)
    else !p.directSuper k)

/-- ClassElement validation. The enclosing ClassTail also requires
heritage for direct super calls in a constructor. A static method
named constructor does not get the constructor exception. -/
theorem Definition.class_check (d : Definition k node core p)
    (method : child element .MethodDefinition = some node)
    (ordinary : child element .ClassStaticBlock = none) :
    validClassElement element = classGuard k p element := by
  unfold validClassElement classGuard permittedName
  simp only [ordinary,method,d.properties.2.2,d.super]
  cases privateToken element with
  | none =>
    cases isStatic element <;> cases named element prototypeName <;>
      cases named element constructorName <;> cases k <;> rfl
  | some t =>
    dsimp only
    cases identifierStringValue t with
    | none => rfl
    | some n =>
      simp only [Option.any,bne]
      cases n == privateConstructor <;> cases isStatic element <;>
        cases named element prototypeName <;> cases named element constructorName <;>
        cases k <;> rfl

end Ecma262.Runtime.MethodDefinitionAudit
