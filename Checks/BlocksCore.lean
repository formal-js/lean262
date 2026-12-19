import Ecma262.Runtime.StatementAudit.BlocksCore
import Checks.BodiesCore
import Checks.BindingsCore
import Checks.Refinement

namespace Checks.BlocksCore
open Ecma262 Ecma262.Runtime Ecma262.Grammar StatementAudit SourceCode ScriptSyntax
open Checks.ClassSyntax (MatchNT left right)
open Checks.BodiesCore (expression thrown pause exit)
open ExpressionCoverage (core)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {xs ys : Grammar.Stream}

def item (body : MatchNT .Statement xs) : MatchNT .StatementListItem xs := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  exact body (rest := rest) .done

def single (body : MatchNT .Statement xs) : MatchNT .StatementList xs := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  exact item body (rest := rest) .done

def append (prior : MatchNT .StatementList xs) (last : MatchNT .Statement ys) :
    MatchNT .StatementList (xs ++ ys) := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := xs ++ ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl more
  rw [List.append_assoc]
  exact prior (item last (rest := rest) .done)

def wrap (xs : Grammar.Stream) := left :: (xs ++ [right])

def block (list : MatchNT .StatementList xs) : MatchNT .BlockStatement (wrap xs) := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := wrap xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  prefixRule (wrap xs) leaving rest
  simp only [wrap,List.cons_append,List.append_assoc]
  exact .word rfl (.take (list (rest := right :: rest) (.word rfl .done)))

def nest (list : MatchNT .StatementList xs) : MatchNT .Statement (wrap xs) := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := wrap xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  exact block list (rest := rest) .done

def sample (list : MatchNT .StatementList xs) : Parse {} .BlockStatement [] (wrap xs) := by
  unfold Parse
  rw [← List.append_nil (wrap xs)]
  exact block list (rest := []) .done

/-- The inner list consists of an expression statement and a throw.
The outer list includes a debugger statement before the nested block. -/
def mixed := sample (append (single pause) (nest (append (single expression) thrown)))
def jump := sample (single (nest (single exit)))

theorem shapes :
    Blocks.simpleTree (root mixed) = true ∧ core (root mixed) = true ∧
    Blocks.simpleTree (root jump) = false ∧ core (root jump) = true :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem accepted_site {r : Realm} {opts : Options} {s : Site} {n y : Node}
    (ok : Accepted .script (sourceFeatures r opts) src n) (req : Request r n y s .BlockStatement)
    (clean : core n = true) (leaf : s.tree = root mixed) :
    Local r opts (config r (base r) n) y s :=
  Blocks.local_core ok req rfl clean (by rw [leaf];exact shapes.1)

def setBrowser (r : Realm) (b : Bool) := {r with browser := b}

theorem plan (r : Realm) (path : List Nat) :
    let web := Blocks.legacy r {}
    let debug := plain .debugger
    let expr := plain (.expression (.literal (.boolean false)))
    let abrupt := plain (.throw Checks.PatternAudit.rhs.code)
    Runtime.LoopAudit.compile r {} (root mixed) path {} false =
      .ok (.body (Blocks.result web [debug,Blocks.result web [expr,abrupt]])) := by
  have eq : r = setBrowser r r.browser := rfl
  rw [eq]
  generalize r.browser = b
  cases b <;> rfl

open Checks.ClassSyntax (binding bindingC varToken eqToken semi className)
open Checks.PatternAudit (nestedBinding declaration variableTokens thisT thisRhs nestedProgram rhs)
open Checks.BindingsCore (initialized constant thisEntry)

def varPattern : MatchNT .Statement variableTokens := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := variableTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl more
  prefixRule variableTokens leaving rest
  refine .word (t := varToken) rfl ?_
  refine Derivation.call (part := declaration) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := declaration) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (nestedBinding (rest := eqToken :: thisT :: semi :: rest) ?_) rfl .done
  exact initialized thisRhs (rest := semi :: rest) .done

def constTokens := [constant,binding,eqToken,thisT,semi]

def localConst : MatchNT .StatementList constTokens := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := constTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  refine Derivation.call (part := constTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := constTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  prefixRule constTokens leaving rest
  refine Derivation.call (part := [constant]) (ts := binding :: eqToken :: thisT :: semi :: rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word rfl .done) rfl ?_
  refine Derivation.call (part := [binding,eqToken,thisT]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [binding,eqToken,thisT] leaving (semi :: rest)
  exact bindingC (rest := eqToken :: thisT :: semi :: rest)
    (.take (initialized thisRhs (rest := semi :: rest) .done))

def shadowing := sample (append (single varPattern) (nest localConst))
def collision := sample (append localConst (nest (single varPattern)))

/-- The same declarations in reverse nesting order pass the structural
test. Acceptance decides whether the var crosses a conflicting scope. -/
theorem separate_checks :
    Blocks.simpleTree (root shadowing) = true ∧ Blocks.simpleTree (root collision) = true ∧
    validStatements {} false false (root shadowing) = .ok () ∧
    validStatements {} false false (root collision) = .error .syntaxError :=
  ⟨rfl,rfl,rfl,rfl⟩

def destructure (_r : Realm) : List JSString × IR.Binding :=
  ([className],.pattern rhs.code nestedProgram)

theorem declaration_plan (r : Realm) (path : List Nat) :
    let web := Blocks.legacy r {}
    let v := ScriptSyntax.variables false [destructure r]
    let c := DeclarationAudit.lexicalBody false .constant [thisEntry]
    Runtime.LoopAudit.compile r {} (root shadowing) path {} false =
      .ok (.body (Blocks.result web [v,Blocks.result web [c]])) ∧
    Runtime.LoopAudit.compile r {} (root collision) path {} false = .error .syntaxError := by
  have eq : r = setBrowser r r.browser := rfl
  rw [eq]
  generalize r.browser = b
  cases b <;> exact ⟨rfl,rfl⟩


open Checks.Refinement (awaitToken usingToken awaitUsingHead)
open Checks.ASI.SourceCheck (letter longer)

def assignmentTokens := [binding,eqToken,thisT]

def assignment : MatchNT .BindingList assignmentTokens := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := assignmentTokens) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl more
  prefixRule assignmentTokens leaving rest
  exact bindingC (rest := eqToken :: thisT :: rest)
    (.take (initialized thisRhs (rest := rest) .done))

def syncTokens := [usingToken,binding,eqToken,thisT,semi]

def syncList : MatchNT .StatementList syncTokens := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := syncTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  refine Derivation.call (part := syncTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := syncTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := syncTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule syncTokens leaving rest
  exact .word (t := usingToken) rfl (.noLT rfl (assignment (rest := semi :: rest) (.word rfl .done)))

def syncBlock := sample (single (nest syncList))

def usingCover : MatchNT .CoverAwaitExpressionAndAwaitUsingDeclarationHead [awaitToken,usingToken] := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := [awaitToken,usingToken]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := awaitToken) rfl ?_) rfl more
  iterate 5 prefixRule [usingToken] leaving rest
  refine Derivation.call (part := [usingToken]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule [usingToken] leaving rest
  refine Derivation.call (part := [usingToken]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := usingToken) ?_ .done) rfl .done
  exact longer (longer (longer (longer (letter 117 rfl) 115 rfl) 105 rfl) 110 rfl) 103 rfl .done

def asyncTokens := awaitToken :: syncTokens

def asyncBlock : Parse {} .BlockStatement [.on .Await] (wrap asyncTokens) := by
  firstRule (wrap asyncTokens)
  firstRule (wrap asyncTokens)
  refine .word (t := left) rfl (.take ?_)
  refine Derivation.call (part := asyncTokens) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := asyncTokens) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := asyncTokens) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := asyncTokens) (ts := [right]) (r := ⟨[(.Await,true)],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp; rfl) ?_ rfl .done
  prefixRule asyncTokens leaving [right]
  exact usingCover (rest := [binding,eqToken,thisT,semi,right])
    (.noLT rfl (assignment (rest := [semi,right]) (.word rfl .done)))

def refinedBlock := (root asyncBlock).fold fun node children => match node with
  | .production .CoverAwaitExpressionAndAwaitUsingDeclarationHead .. => root awaitUsingHead
  | .production nt ts ρ _ => .production nt ts ρ children
  | _ => node

theorem refined : FullyRefines {} (root asyncBlock) refinedBlock := by
  refine ⟨.production (.cons (.production (.cons .unchanged (.cons ?_ (.cons .unchanged .nil)))) .nil),rfl⟩
  iterate 4 refine .production (.cons ?_ .nil)
  exact .awaitUsing (.production .CoverAwaitExpressionAndAwaitUsingDeclarationHead
    [awaitToken,usingToken] _ _) rfl awaitUsingHead .unchanged


theorem resources_covered :
    Blocks.simpleTree (root syncBlock) = true ∧ Blocks.simpleTree refinedBlock = true ∧
    validStatements {} false false (root syncBlock) = .ok () ∧
    validStatements {} false false refinedBlock = .ok () ∧
    validStatements {} false false (root asyncBlock) =
      .error (.invalidTree (some .BlockStatement)) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The generated sync declaration marks the inner list for disposal.
The enclosing block consumes this flag before the outer block runs. -/
theorem sync_plan (r : Realm) (path : List Nat) :
    let web := Blocks.legacy r {}
    let decl := DeclarationAudit.lexicalBody false .resource [thisEntry]
    decl.run r = lexicalDeclaration r false (some .sync) ((bindingItems [thisEntry]).map (·.denote r)) ∧
    decl.usingDecl = true ∧ (Blocks.result web [decl]).usingDecl = false ∧
    Runtime.LoopAudit.compile r {} (root syncBlock) path {} false =
      .ok (.body (Blocks.result web [Blocks.result web [decl]])) := by
  have eq : r = setBrowser r r.browser := rfl
  rw [eq]
  generalize r.browser = b
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Only the supplemental parse is used for the async declaration. It
installs asynchronous disposal and carries the realm's sync fallback. -/
theorem async_plan (r : Realm) (path : List Nat) :
    let web := Blocks.legacy r {}
    let decl := DeclarationAudit.lexicalBody false .asyncResource [thisEntry]
    decl.run r = lexicalDeclaration r false (some (.asyncDispose (wrapDisposeMethod r)))
        ((bindingItems [thisEntry]).map (·.denote r)) ∧
    decl.usingDecl = true ∧ (Blocks.result web [decl]).usingDecl = false ∧
    Runtime.LoopAudit.compile r {} refinedBlock path {} false =
      .ok (.body (Blocks.result web [decl])) := by
  have eq : r = setBrowser r r.browser := rfl
  rw [eq]
  generalize r.browser = b
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Checks.BlocksCore
