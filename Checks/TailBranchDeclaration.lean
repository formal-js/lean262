import Checks.TailBranchSyntax
import Ecma262.Runtime.Tail.Resources.Branch
import Ecma262.Runtime.StrictMode.Traversal

namespace Checks.TailBranch
open Ecma262 Grammar Runtime Runtime.Tail.Resources
open Checks.ASI.SourceCheck (letter)
open Checks.ClassSyntax (MatchNT)
open Branch (keyF)
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def keyword : Token := {text := [99,111,110,115,116]}
def nameF : Token := {text := [70],leading := [32]}
def eqTok : Token := {text := [61]}
def semi : Token := {text := [59]}
def bindingTokens := nameF :: eqTok :: source
def declaration := keyword :: bindingTokens ++ [semi]

def bindingF : MatchNT .BindingIdentifier [nameF] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [nameF]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [nameF]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := nameF) ?_ .done) rfl .done
  exact letter 70 rfl .done

def decl : Parse {} .LexicalDeclaration [.on .In] declaration := by
  prefixRule declaration leaving []
  refine Derivation.call (part := [keyword]) (ts := bindingTokens ++ [semi])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp)
    (.word (t := keyword) rfl .done) rfl ?_
  refine Derivation.call (part := bindingTokens) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
  prefixRule bindingTokens leaving [semi]
  refine bindingF (rest := eqTok :: source ++ [semi]) (.take ?_)
  prefixRule (eqTok :: source) leaving [semi]
  refine .word (t := eqTok) rfl ?_
  exact Derivation.call (part := source) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (asArrow (rest := [semi]) .done) rfl .done

def tree : { n : Node // Refines {} (root decl) n } := by
  refine' ⟨?_,?_⟩
  rotate_left
  refine' .production (.cons .unchanged (.cons ?_ (.cons .unchanged .nil)))
  rotate_left
  refine' .production (.cons ?_ .nil)
  rotate_left
  iterate 2 refine' .production (.cons .unchanged (.cons ?_ .nil)); rotate_left
  refine' .production (.cons ?_ .nil)
  rotate_left
  refine' .production (.cons .unchanged (.cons .unchanged (.cons ?_ .nil)))
  rotate_left
  iterate 3 refine' .production (.cons ?_ .nil); rotate_left
  refine' .production (.cons .unchanged (.cons .unchanged
    (.cons ?_ (.cons .unchanged (.cons .unchanged .nil)))))
  rotate_left
  iterate 17 refine' .production (.cons ?_ .nil); rotate_left
  exact .callMember _ rfl (callMember _) .unchanged

def recursive : OrdinaryFunctionSyntax :=
  let path := [1,0,1,1,0]
  let n := (Runtime.AnnexC.occurrence tree.val path).getD tree.val
  ⟨sourceText n.span,n.children[0]?.getD n,n.children[2]?.getD n,true,false,path.reverse,{}⟩

theorem whole_text : sourceText tree.val.span =
    [99,111,110,115,116,32,70,61,120,61,62,120,63,70,40,120,45,49,110,41,58,120,59] := rfl

def items : List IR.Binding :=
  [.identifier keyF (some (ScriptSyntax.arrowExpression recursive).code)]

def statement : ScriptBody :=
  {code := .lexical true none items,lexical := [⟨keyF,true⟩],
    blockScope := some [.lexical [keyF] true]}

theorem translation (r : Realm) :
    ScriptSyntax.translateBody r {strict := true} {} tree.val = .ok (.body statement) := by
  have check (b : Bool) : let a := {r with browser := b}
      ScriptSyntax.translateBody a {strict := true} {} tree.val = .ok (.body statement) := by
    cases b <;> rfl
  exact check r.browser

theorem recursion (r : Realm) (h : Heap) (ctx : ExecutionContext) (id : EnvId) :
    Branch.Compiled {} r (ArrowAudit.closure h ctx id recursive) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  have check (b : Bool) : let a := {r with browser := b}
      compileFunction a (ArrowAudit.closure h ctx id recursive) {} =
        .ok (Branch.code (Branch.body a)) := by
    cases b <;> rfl
  exact check r.browser

end Checks.TailBranch
