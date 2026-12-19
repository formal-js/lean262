import Ecma262.Runtime.StatementAudit.Classes
import Ecma262.Runtime.SourceDecision
import Checks.ClassSyntax

namespace Checks.ClassSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.StatementAudit
open Checks.ClassSyntax (keyword binding bindingC left right className mixedScript mixedTree atPath)
open SourceCode ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def tokens := [keyword,binding,left,right]

def parsed : Parse {} .Script [] tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 2
    refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  iterate 2
    refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := keyword) rfl ?_) rfl .done
  refine bindingC (rest := [left,right]) ?_
  exact Derivation.call (part := [left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip (.word rfl (.skip (.word rfl .done)))) rfl .done

def classPath := [0,0,0,0,0]
def classItem := atPath (root parsed) [0,0,0]
def classSite : Site := ⟨atPath (root parsed) classPath,classPath,false⟩


/-- The lowered declaration of a class named `C` without heritage. -/
def declBody (tree : Checks.ClassSyntax.Lowered) : ScriptBody :=
  {code := .classDeclaration tree.source none tree.elements tree.sourceFlags (some className),
   lexical := [⟨className,false⟩]}

theorem direct (r : Realm) (opts : Options) :
    Classes.Ready r opts (root parsed) classItem classSite .ClassDeclaration ∧
    Local r opts (config r (base r) (root parsed)) classItem classSite ∧
    topLevelLexicallyDeclaredNames classItem = .ok [className] ∧
    topLevelVarDeclaredNames classItem = .ok [] ∧
    StrictMode.atPath false (root parsed) (classPath.reverse ++ [1]) = some true := by
  refine ⟨Classes.ready_plain rfl rfl,?_,rfl,rfl,rfl⟩
  let code : Checks.ClassSyntax.Lowered := ⟨sourceText tokens,[],{annexB := r.browser}⟩
  refine ⟨(declBody code),?_,⟨_,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  simp only [config,base,Bool.or_self]
  rfl

/-- The private field and static block retain the source order and their
separate sites. Neither contributes another lexical or var name. -/
theorem mixed (r : Realm) :
    let tree := root mixedScript
    let s : Site := ⟨atPath (root mixedScript) classPath,classPath,false⟩
    Local r {} (config r (base r) tree) (atPath (root mixedScript) [0,0,0]) s ∧
    ClassAudit.Corresponds ((mixedTree r.browser).denote r) s.tree := by
  refine ⟨⟨(declBody (mixedTree r.browser)),?_,⟨_,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,
    ⟨rfl,rfl,rfl,rfl⟩⟩
  simp only [config,base,Bool.or_self]
  rfl

theorem simple (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration)
    (noBase : s.tree.contains .ClassHeritage = false)
    (noElements : s.tree.contains .ClassElement = false) :
    Local r opts (config r (base r) n) y s :=
  Classes.local_plain ok req rfl noBase noElements

def emptyElement : Checks.ClassSyntax.MatchNT .ClassElement [Checks.ClassSyntax.semi] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [Checks.ClassSyntax.semi]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (by simp) (.word rfl .done) rfl next

def semis := Checks.ClassSyntax.scriptDerivation
  (Checks.ClassSyntax.appendElement (Checks.ClassSyntax.singleton emptyElement) emptyElement)

theorem empty_elements (r : Realm) :
    let tree := root semis
    let s : Site := ⟨atPath (root semis) classPath,classPath,false⟩
    let a := atPath (root semis) Checks.ClassSyntax.firstPath
    let b := atPath (root semis) Checks.ClassSyntax.secondPath
    let code : Checks.ClassSyntax.Lowered := ⟨sourceText s.tree.span,
      [⟨a,.empty⟩,⟨b,.empty⟩],{annexB := r.browser}⟩
    LoopAudit.compile r {} s.tree s.path (config r (base r) tree) s.tail =
      .ok (.body ((declBody code))) ∧
    ClassAudit.Corresponds (code.denote r) s.tree := by
  refine ⟨?_,⟨rfl,rfl,rfl,rfl⟩⟩
  simp only [config,base,Bool.or_self]
  rfl

theorem no_members (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration)
    (noBase : s.tree.contains .ClassHeritage = false)
    (noMethods : s.tree.contains .MethodDefinition = false)
    (noFields : s.tree.contains .FieldDefinition = false)
    (noBlocks : s.tree.contains .ClassStaticBlock = false) :
    Local r opts (config r (base r) n) y s :=
  Classes.local_simple ok req rfl noBase noMethods noFields noBlocks

def accepted (s : String) : Bool :=
  let src : Source := s.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩
  match SourceDecision.totalAccepted .script {} src with
  | .yes _ _ => true
  | .no _ => false

#guard accepted "class C {}"
#guard accepted "class C {;;}"
#guard accepted "class C extends B { #x; static {} }"
#guard !accepted "class {}"
#guard !accepted "class eval {}"
#guard !accepted "class C {} var C;"

end Checks.ClassSupport
