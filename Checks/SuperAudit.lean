import Ecma262.Runtime.SuperAudit
import Checks.ModuleSyntax

namespace Checks.SuperAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime.SuperAudit
open Checks.ModuleSyntax (cfg identifierToken nameX)

def kw : Token := ⟨[115,117,112,101,114],false,[]⟩
def dot : Token := ⟨[46],false,[]⟩
def left : Token := ⟨[40],false,[]⟩
def right : Token := ⟨[41],false,[]⟩

def invocation : Parse cfg .CallExpression [] [kw,left,right] := by
  refine Derivation.call (part := [kw,left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [kw,left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := kw) rfl ?_) rfl .done
  exact Derivation.call (part := [left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := left) rfl (.word (t := right) rfl .done)) rfl .done

def property : Parse cfg .MemberExpression [] [kw,dot,nameX] := by
  refine Derivation.call (part := [kw,dot,nameX]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  exact Derivation.call (part := [kw,dot,nameX]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp)
    (.word (t := kw) rfl (.word (t := dot) rfl (.token (t := nameX) (identifierToken _) .done)))
    rfl .done

theorem invocation_found :
    containsNonterminal (root invocation) .SuperCall = true ∧
    containsSymbol (root invocation) (.terminal "super") = true :=
  ⟨rfl,(Proper.parsed invocation).contains (.inl rfl) rfl⟩

theorem property_found :
    containsNonterminal (root property) .SuperProperty = true ∧
    containsSymbol (root property) (.terminal "super") = true :=
  ⟨rfl,(Proper.parsed property).contains (.inr rfl) rfl⟩

/-- Exercises the computed-property route separately from the route
through a class initializer, which is invisible to the ClassTail query. -/
def prod (nt : NT) (cs : List Node) := Node.production nt (cs.flatMap Node.span) (fun _ => false) cs
def field (name : Node) (init : Node) := prod .ClassBody [
  prod .ClassElementList [prod .ClassElement [
    prod .FieldDefinition [prod .ClassElementName [prod .PropertyName [name]],init]]]]

theorem field_queries :
    let exposed := field (prod .ComputedPropertyName [root property]) (prod .Initializer [])
    let hidden := field (prod .LiteralPropertyName []) (prod .Initializer [root property])
    computedPropertyContains exposed (.nt .SuperProperty) = true ∧
    containsSymbol (prod .ClassTail [exposed]) (.terminal "super") = true ∧
    containsNonterminal (prod .ClassTail [hidden]) .SuperProperty = false ∧
    containsSymbol (prod .ClassTail [hidden]) (.terminal "super") = false :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- An arbitrary hand-written tree could contain a token with a
nonterminal tag. The generated grammar rules exclude that case. -/
theorem malformed (c : Config) (goal : NT) (args : List Argument) (src : Source) :
    let fake := prod .Script [.token .SuperCall kw []]
    containsSymbol fake (.terminal "super") = false ∧
    containsNonterminal fake .SuperCall = true ∧
    ¬ASI.RefinedText c goal args src fake := by
  intro fake
  refine ⟨rfl,rfl,?_⟩
  intro parsed
  have absent : containsSymbol fake (.terminal "super") = false := rfl
  have disabled := (noSuper parsed absent).1
  contradiction

end Checks.SuperAudit
