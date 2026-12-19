import Ecma262.Runtime.StatementAudit.Bindings
import Checks.ClassSyntax
import Checks.Declarations

namespace Checks.BindingSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.StatementAudit
open Checks.ClassSyntax (binding bindingC varToken semi className)
open Bindings

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def sep : Token := {text := [44]}
def tokens := [varToken,binding,sep,binding,semi]

/-- A repeated name, with the actual left-recursive list and both
BindingIdentifier token derivations. -/
def repeated : Parse {} .VariableStatement [] tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := varToken) rfl ?_) rfl .done
  refine Derivation.call (part := [binding,sep,binding]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := [binding]) (ts := [sep,binding,semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · exact Derivation.call (part := [binding]) (ts := [sep,binding,semi]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (bindingC (.skip .done)) rfl .done
  · exact Derivation.call (part := [binding]) (ts := [semi]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (bindingC (.skip .done)) rfl .done

def restored := ASI.restoreSpans [false,false,false,false,true] (root repeated)

def repeatedItem :=
  Node.production .StatementListItem restored.span (fun _ => false)
    [.production .Statement restored.span (fun _ => false) [restored]]

def repeatedSite : Site := ⟨restored,[0,0,0,0,0],false⟩

theorem retained_names (r : Realm) (opts : ScriptSyntax.Options) (n : Node) :
    restored.span = [varToken,binding,sep,binding] ∧
    boundNames restored = .ok [className,className] ∧
    topLevelVarDeclaredNames repeatedItem = .ok [className,className] ∧
    Ready r opts n repeatedItem repeatedSite .VariableStatement :=
  ⟨rfl,rfl,rfl,ready_plain rfl rfl⟩

theorem repeated_local (r : Realm) :
    Local r {} {} repeatedItem repeatedSite := by
  let entry : List JSString × IR.Binding := ([className],.identifier className none)
  refine ⟨ScriptSyntax.variables false [entry,entry],rfl,?_,rfl,rfl,rfl⟩
  exact ⟨_,rfl,rfl,rfl⟩

def lexicalItem := ((root Checks.Declarations.lexicalList).children.headD (.terminal []))
def lexicalTree := (lexicalItem.children.headD (.terminal [])).children.headD (.terminal [])
def lexicalSite : Site := ⟨lexicalTree,[0,0,0,0,0],false⟩

theorem await_identifier (r : Realm) :
    Ready r {} lexicalTree lexicalItem lexicalSite .LexicalDeclaration ∧
    Local r {} {} lexicalItem lexicalSite := by
  refine ⟨ready_plain rfl rfl,?_⟩
  let name := Checks.Declarations.a
  refine ⟨DeclarationAudit.lexicalBody false .mutable [([name],.identifier name none)],rfl,?_,
    rfl,rfl,rfl⟩
  exact ⟨_,rfl,rfl,rfl⟩

theorem script_resources_excluded
    (ok : SourceCode.Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LexicalDeclaration) :
    StatementErrors.containsUsing s.tree = false := (lexical_item ok req).2

end Checks.BindingSupport
