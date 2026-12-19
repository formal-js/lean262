import Checks.ASI
import Ecma262.Runtime.ClassDefinition
import Ecma262.Runtime.Script

namespace Checks.ClassSyntax
open Ecma262 Ecma262.Runtime Ecma262.Grammar

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def keyword : Token := {text := [99,108,97,115,115]}
def binding : Token := {text := [67], leading := [32]}
def left : Token := {text := [123]}
def right : Token := {text := [125]}
def privateX : Token := {text := [35,120]}
def semi : Token := {text := [59]}
def staticWord : Token := {text := [115,116,97,116,105,99]}
def className : JSString := ⟨[67],by decide⟩
def xName : JSString := ⟨[35,120],by decide⟩

/-- Plug a derivation into its actual continuation, retaining the
grammar parameters and every token of the unconsumed suffix. -/
abbrev MatchNT (nt : NT) (tokens : Stream) :=
  ∀ {ρ args rest out body}, Derivation {} (productions {}) ρ body rest out →
    Derivation {} (productions {}) ρ (.call nt args :: body) (tokens ++ rest) out

def bindingC : MatchNT .BindingIdentifier [binding] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [binding]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [binding]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := binding) ?_ .done) rfl .done
  exact Checks.ASI.SourceCheck.letter 67 rfl .done

def privateField : MatchNT .ClassElement [privateX,semi] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [privateX,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  refine Derivation.call (part := [privateX]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := [privateX]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.token ?_ .done) rfl (.skip .done)
  refine Derivation.call (part := input privateX.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [35]) (ts := input [120]) rfl ?_) rfl .done
  exact Checks.ASI.SourceCheck.letter 120 rfl .done

def staticBlock : MatchNT .ClassElement [staticWord,left,right] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [staticWord,left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl next
  refine Derivation.call (part := [staticWord,left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl ?_)) rfl .done
  refine Derivation.call (part := []) (ts := right :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact Derivation.call (part := []) (ts := right :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

def singleton {xs : Stream} (element : MatchNT .ClassElement xs) :
    MatchNT .ClassElementList xs := by
  intro ρ args rest out body next
  exact Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (element .done) rfl next

def appendElement {xs ys : Stream} (prior : MatchNT .ClassElementList xs)
    (element : MatchNT .ClassElement ys) : MatchNT .ClassElementList (xs ++ ys) := by
  intro ρ args rest out body next
  refine Derivation.call (part := xs ++ ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  rw [List.append_assoc]
  exact prior (element .done)

def tailTokens (xs : Stream) := left :: (xs ++ [right])

def tailDerivation {xs : Stream} (elements : MatchNT .ClassElementList xs) :
    MatchNT .ClassTail (tailTokens xs) := by
  intro ρ args rest out body next
  refine Derivation.call (part := tailTokens xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip (.word rfl (.take ?_))) rfl next
  change Derivation _ _ _ _ ((xs ++ [right]) ++ rest) rest
  rw [List.append_assoc]
  exact Derivation.call (part := xs) (ts := right :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (elements .done) rfl (.word rfl .done)

def declTokens (xs : Stream) := keyword :: binding :: tailTokens xs

def declaration {xs : Stream} (elements : MatchNT .ClassElementList xs) :
    MatchNT .ClassDeclaration (declTokens xs) := by
  intro ρ args rest out body next
  refine Derivation.call (part := declTokens xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl next
  exact bindingC (tailDerivation elements .done)

def scriptDerivation {xs : Stream} (elements : MatchNT .ClassElementList xs) :
    Parse {} .Script [] (declTokens xs) := by
  rw [← List.append_nil (declTokens xs)]
  refine Derivation.call (part := declTokens xs) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 2 refine Derivation.call (part := declTokens xs) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  iterate 2 refine Derivation.call (part := declTokens xs) (ts := []) (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact declaration elements .done

def expression {xs : Stream} (elements : MatchNT .ClassElementList xs) :
    Parse {} .ClassExpression [] (keyword :: tailTokens xs) := by
  rw [← List.append_nil (keyword :: tailTokens xs)]
  refine Derivation.call (part := keyword :: tailTokens xs) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.skip ?_)) rfl .done
  exact tailDerivation elements .done

def namedExpression {xs : Stream} (elements : MatchNT .ClassElementList xs) :
    Parse {} .ClassExpression [] (declTokens xs) := by
  rw [← List.append_nil (declTokens xs)]
  refine Derivation.call (part := declTokens xs) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.take ?_)) rfl .done
  exact bindingC (tailDerivation elements .done)

def fieldScript := scriptDerivation (singleton privateField)
def duplicateScript := scriptDerivation (appendElement (singleton privateField) privateField)
def mixedScript := scriptDerivation (appendElement (singleton privateField) staticBlock)
def anonymous := expression (singleton privateField)
def named := namedExpression (singleton privateField)

theorem preserved_script_text :
    sourceText (root fieldScript).span = [99,108,97,115,115,32,67,123,35,120,59,125] := rfl

def varToken : Token := {text := [118,97,114]}
def eqToken : Token := {text := [61]}
def anonTokens := keyword :: tailTokens [privateX,semi]
def variableDecl := binding :: eqToken :: anonTokens
def variableTokens := varToken :: (variableDecl ++ [semi])

/-- var C = class { #x; }; through the full precedence chain. -/
def variableScript : Parse {} .Script [] variableTokens := by
  refine Derivation.call (part := variableTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  iterate 3 refine Derivation.call (part := variableTokens) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := variableTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := variableTokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl .done
  refine Derivation.call (part := variableDecl) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := variableDecl) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (bindingC (.take ?_)) rfl .done
  refine Derivation.call (part := eqToken :: anonTokens) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl ?_) rfl .done
  iterate 19 refine Derivation.call (part := anonTokens) (ts := [semi]) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := anonTokens) (ts := [semi])
    (r := ⟨[],[.call .ClassExpression [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine Derivation.call (part := anonTokens) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.skip ?_)) rfl .done
  exact tailDerivation (singleton privateField) .done

theorem duplicate_error (r : Realm) :
    ScriptSyntax.translatedScript r {} {} (root duplicateScript) = .error .syntaxError := by rfl

/-- Tree addresses are stored leaf-first, as in TemplateSite.path.
Require the indexed node to exist in the actual derived tree. -/
def atPath? (node : Node) : List Nat → Option Node
  | [] => some node
  | i :: tail => (atPath? node tail).bind (fun p => p.children[i]?)

def atPath (node : Node) (address : List Nat)
    (existsNode : (atPath? node address).isSome := by decide +kernel) : Node :=
  (atPath? node address).get existsNode

def fieldElement (node : Node) (address : List Nat) : IR.ClassElement :=
  ⟨node,.field (.privateIdentifier xName) none (0 :: address)⟩

/-- The lowered parts of a class without heritage. -/
structure Lowered where
  source : Source
  elements : List IR.ClassElement
  sourceFlags : SourceFlags

/-- The lowered class expression with these parts. -/
def Lowered.expr (t : Lowered) (binding : Option JSString) : Runtime.Syntax.Expr :=
  classExpression t.source none t.elements t.sourceFlags binding

/-- The ClassSyntax that the runtime evaluates for lowered parts. -/
def Lowered.denote (t : Lowered) (r : Realm) : Runtime.ClassSyntax :=
  ⟨t.source,none,t.elements.map (·.denote r),t.sourceFlags⟩

def declarationPath := [0,0,1,2,0,0,0,0,0]
def fieldTree (browser : Bool := false) : Lowered :=
  ⟨sourceText (declTokens [privateX,semi]),
    [fieldElement (atPath (root fieldScript) declarationPath) declarationPath],{annexB := browser}⟩

def declared (tree : Lowered) : ScriptBody :=
  ScriptBody.list [{code := .classDeclaration tree.source none tree.elements tree.sourceFlags (some className),
                    lexical := [⟨className,false⟩]}]

theorem translate_declaration (r : Realm) :
    ScriptSyntax.translatedScript r {} {} (root fieldScript) = .ok (declared (fieldTree r.browser)) := by rfl

def anonymousPath := [0,0,1,1]
def anonymousTree : Lowered :=
  ⟨sourceText anonTokens,
    [fieldElement (atPath (root anonymous) anonymousPath) anonymousPath],{}⟩

theorem translate_anonymous (r : Realm) :
    ScriptSyntax.translateBody r {} {} (root anonymous) =
      .ok (.expr (anonymousTree.expr none)) := by rfl

def namedPath := [0,0,1,2]
def namedTree : Lowered :=
  ⟨sourceText (declTokens [privateX,semi]),
    [fieldElement (atPath (root named) namedPath) namedPath],{}⟩

theorem translate_named (r : Realm) :
    ScriptSyntax.translateBody r {} {} (root named) =
      .ok (.expr (namedTree.expr (some className))) := by rfl

def inferredPath := anonymousPath ++ List.replicate 20 0 ++ [1,1,0,1,0,0,0,0,0]
def inferredTree (browser : Bool := false) : Lowered :=
  ⟨sourceText anonTokens,
    [fieldElement (atPath (root variableScript) inferredPath) inferredPath],{annexB := browser}⟩

theorem translate_inferred (r : Realm) :
    ScriptSyntax.translatedScript r {} {} (root variableScript) =
      .ok (ScriptBody.list [ScriptSyntax.variables false
        [([className],.identifier className (some ((inferredTree r.browser).expr none).code))]]) := by rfl

def firstPath := [0,0,0,1,2,0,0,0,0,0]
def secondPath := [1,0,1,2,0,0,0,0,0]
def mixedTree (browser : Bool := false) : Lowered :=
  ⟨sourceText (declTokens [privateX,semi,staticWord,left,right]),
    [fieldElement (atPath (root mixedScript) firstPath) firstPath,
     ⟨atPath (root mixedScript) secondPath,
       .block (atPath (root mixedScript) (2 :: 0 :: secondPath)) (0 :: secondPath)⟩],{annexB := browser}⟩

theorem translate_mixed (r : Realm) :
    ScriptSyntax.translatedScript r {} {} (root mixedScript) = .ok (declared (mixedTree r.browser)) := by rfl

def ctorToken : Token := {text := [99,111,110,115,116,114,117,99,116,111,114]}
def lp : Token := {text := [40]}
def rp : Token := {text := [41]}
def ctorTokens := [ctorToken,lp,rp,left,right]

open Checks.ASI.SourceCheck (letter longer) in
def ctorIdentifier : Checks.ASI.SourceCheck.Name ctorToken.text :=
  longer (longer (longer (longer (longer (longer (longer (longer (longer (longer
    (letter 99 rfl) 111 rfl) 110 rfl) 115 rfl) 116 rfl) 114 rfl) 117 rfl) 99 rfl)
    116 rfl) 111 rfl) 114 rfl

def explicitCtor : MatchNT .ClassElement ctorTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := ctorTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := ctorTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [ctorToken]) (ts := lp :: rp :: left :: right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · iterate 2 refine Derivation.call (part := [ctorToken]) (ts := lp :: rp :: left :: right :: rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact .token (ctorIdentifier .done) .done
  refine Derivation.call (part := []) (ts := rp :: left :: right :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl (.word rfl ?_))
  · exact Derivation.call (part := []) (ts := rp :: left :: right :: rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl .done
  refine Derivation.call (part := []) (ts := right :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact Derivation.call (part := []) (ts := right :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip .done) rfl .done

def ctorScript := scriptDerivation (singleton explicitCtor)
def duplicateCtor := scriptDerivation (appendElement (singleton explicitCtor) explicitCtor)
def ctorPath := 0 :: declarationPath
def ctorCode (browser : Bool := false) : OrdinaryFunctionSyntax :=
  ⟨sourceText ctorTokens,atPath (root ctorScript) (2 :: ctorPath),
    atPath (root ctorScript) (5 :: ctorPath),true,false,ctorPath,{annexB := browser}⟩
def ctorElement (browser : Bool := false) : IR.ClassElement :=
  ⟨atPath (root ctorScript) declarationPath,
    .method (ctorCode browser) (.property (.text (lit "constructor"))) .ordinary⟩
def ctorTree (browser : Bool := false) : Lowered :=
  ⟨sourceText (declTokens ctorTokens),[ctorElement browser],{annexB := browser}⟩

theorem translate_explicit_ctor (r : Realm) :
    ScriptSyntax.translatedScript r {} {} (root ctorScript) = .ok (declared (ctorTree r.browser)) := by rfl

theorem choose_explicit_ctor (r : Realm) :
    ClassDefinition.constructor (ctorTree.denote r) = some (ctorElement.denote r) ∧
    ClassDefinition.nonConstructors (ctorTree.denote r) = [] := ⟨rfl,rfl⟩

theorem duplicate_ctor_error (r : Realm) :
    ScriptSyntax.translatedScript r {} {} (root duplicateCtor) = .error .syntaxError := by rfl

theorem private_field_record (δ : Dispatch) (h : Heap) (ctx : ExecutionContext)
    (outer : PrivateEnv) (proto ctor : ObjectId) (i : Nat)
    (top : h.contexts.head? = some ctx)
    (scope : ctx.privateEnv = some (.scope outer [⟨i,xName⟩])) :
    Runs δ h (ClassDefinition.evaluateElements (fieldTree.denote ctx.realm) proto ctor) h
      (.ok {instanceFields := [⟨.inr ⟨i,xName⟩,none⟩]}) := by
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,scope]
  exact .done

end Checks.ClassSyntax
