import Checks.ClassSyntax
import Checks.PatternAudit
import Ecma262.Grammar.SourceCode

namespace Checks.ClassAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Checks.ClassSyntax (MatchNT keyword binding left right semi staticWord singleton scriptDerivation)
set_option maxRecDepth 16384
set_option maxHeartbeats 950000

def breakT : Token := {text := [98,114,101,97,107]}
def continueT : Token := {text := [99,111,110,116,105,110,117,101]}

def breakStmt : MatchNT .Statement [breakT,semi] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [breakT,semi]) (ts := rest)
    (r := ⟨[],[.call .BreakStatement [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl next
  prefixRule [breakT,semi] leaving rest
  exact .word (t := breakT) rfl (.word (t := semi) rfl .done)

def continueStmt : MatchNT .Statement [continueT,semi] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [continueT,semi]) (ts := rest)
    (r := ⟨[],[.call .ContinueStatement [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl next
  prefixRule [continueT,semi] leaving rest
  exact .word (t := continueT) rfl (.word (t := semi) rfl .done)

def blockBody {ts : Stream} (stmt : MatchNT .Statement ts) : MatchNT .ClassStaticBlockBody ts := by
  intro ρ args rest out body next
  refine Derivation.call (part := ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule ts leaving rest
  refine .take ?_
  iterate 2 prefixRule ts leaving rest
  exact stmt (rest := rest) .done

def blockTokens (ts : Stream) := staticWord :: left :: (ts ++ [right])

def block {ts : Stream} (stmt : MatchNT .Statement ts) : MatchNT .ClassElement (blockTokens ts) := by
  intro ρ args rest out body next
  refine Derivation.call (part := blockTokens ts) (ts := rest)
    (r := ⟨[],[.call .ClassStaticBlock []],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl next
  prefixRule (blockTokens ts) leaving rest
  refine .word (t := staticWord) rfl (.word (t := left) rfl ?_)
  change Derivation _ _ _ _ ((ts ++ [right]) ++ rest) rest
  rw [List.append_assoc]
  exact blockBody stmt (rest := right :: rest) (.word rfl .done)

def breakScript := scriptDerivation (singleton (block breakStmt))
def continueScript := scriptDerivation (singleton (block continueStmt))

def breakBody : Parse {} .ClassStaticBlockBody [] [breakT,semi] :=
  blockBody breakStmt (rest := []) .done
def continueBody : Parse {} .ClassStaticBlockBody [] [continueT,semi] :=
  blockBody continueStmt (rest := []) .done

/-- Checking label names in isolation cannot detect either of the two
unlabelled jumps. Each static block restarts the nesting check. -/
theorem unlabelled_jumps :
    validClassStaticBlockBody (root breakBody) = true ∧
    validClassStaticBlockBody (root continueBody) = true ∧
    validLabelsFor {strict := true} (root breakBody) = false ∧
    validLabelsFor {strict := true} (root continueBody) = false ∧
    validLabelsFor {} (root breakScript) = true ∧
    validLabelsFor {} (root continueScript) = true := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem isolated_contexts :
    SourceCode.check .script {} (root breakScript) = .error .syntaxError ∧
    SourceCode.check .script {} (root continueScript) = .error .syntaxError :=
  ⟨rfl,rfl⟩

variable (r : Realm)
theorem runtime_rejects_jumps :
    ScriptSyntax.scriptBody r {} breakScript = .error .syntaxError ∧
    ScriptSyntax.scriptBody r {} continueScript = .error .syntaxError := ⟨rfl,rfl⟩

open Checks.PatternAudit (thisRhs thisT)
open Checks.ClassSyntax (lp rp)

def whileT : Token := {text := [119,104,105,108,101]}
def whileTokens (ts : Stream) := whileT :: lp :: thisT :: rp :: ts

def localLoop {ts : Stream} (stmt : MatchNT .Statement ts) :
    MatchNT .Statement (whileTokens ts) := by
  intro ρ args rest out body next
  refine Derivation.call (part := whileTokens ts) (ts := rest)
    (r := ⟨[],[.call .BreakableStatement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl next
  prefixRule (whileTokens ts) leaving rest
  refine Derivation.call (part := whileTokens ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule (whileTokens ts) leaving rest
  refine .word (t := whileT) rfl (.word (t := lp) rfl ?_)
  refine Derivation.call (part := [thisT]) (ts := rp :: (ts ++ rest)) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (thisRhs (rest := rp :: (ts ++ rest)) .done) rfl (.word rfl ?_)
  exact stmt (rest := rest) .done

def localBreak := scriptDerivation (singleton (block (localLoop breakStmt)))
def localContinue := scriptDerivation (singleton (block (localLoop continueStmt)))

theorem local_loop_allowed :
    SourceCode.check .script {} (root localBreak) = .ok () ∧
    SourceCode.check .script {} (root localContinue) = .ok () ∧
    (ScriptSyntax.scriptBody r {} localBreak).toOption.isSome = true ∧
    (ScriptSyntax.scriptBody r {} localContinue).toOption.isSome = true :=
  ⟨rfl,rfl,rfl,rfl⟩

open Checks.ClassSyntax (privateX privateField appendElement xName bindingC)
open Checks.PatternAudit (lb rb spacedThis)
def dot : Token := {text := [46]}
def extendsT : Token := {text := [101,120,116,101,110,100,115],leading := [32]}
def accessTokens := [spacedThis,dot,privateX]

def privateAccess : MatchNT .MemberExpression accessTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := accessTokens) (ts := rest)
    (r := ⟨[],[.call .MemberExpression [.pass .Yield,.pass .Await],.word [46],
      .token .PrivateIdentifier []],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl next
  refine Derivation.call (part := [spacedThis]) (ts := dot :: privateX :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl (.token ?_ .done))
  · prefixRule [spacedThis] leaving (dot :: privateX :: rest)
    exact .word (t := spacedThis) rfl .done
  · firstRule (input privateX.text)
    refine .chars (ps := [35]) (ts := input [120]) rfl ?_
    exact Checks.ASI.SourceCheck.letter 120 rfl .done

def keyTokens := lb :: (accessTokens ++ [rb])
def computedField : MatchNT .ClassElement (keyTokens ++ [semi]) := by
  intro ρ args rest out body next
  refine Derivation.call (part := keyTokens ++ [semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  refine Derivation.call (part := keyTokens) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := keyTokens) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip .done)
  refine Derivation.call (part := keyTokens) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule keyTokens leaving (semi :: rest)
  refine .word (t := lb) rfl ?_
  refine Derivation.call (part := accessTokens) (ts := rb :: semi :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  iterate 17 prefixRule accessTokens leaving (rb :: semi :: rest)
  exact privateAccess (rest := rb :: semi :: rest) .done

def forward := scriptDerivation (appendElement (singleton computedField) privateField)
def absent := scriptDerivation (singleton computedField)

theorem computed_scope :
    allPrivateIdentifiersValid (root forward) [] = true ∧
    allPrivateIdentifiersValid (root absent) [] = false ∧
    SourceCode.check .script {} (root forward) = .ok () ∧
    SourceCode.check .script {} (root absent) = .error .syntaxError ∧
    (ScriptSyntax.scriptBody r {} forward).toOption.isSome = true ∧
    ScriptSyntax.scriptBody r {} absent = .error .syntaxError :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def heritageTokens := extendsT :: accessTokens
def tailTokens := heritageTokens ++ [left,privateX,semi,right]
def declarationTokens := keyword :: binding :: tailTokens

def heritageScript : Parse {} .Script [] declarationTokens := by
  firstRule declarationTokens
  refine .take ?_
  iterate 2 firstRule declarationTokens
  iterate 2
    refine Derivation.call (part := declarationTokens) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule declarationTokens
  refine .word (t := keyword) rfl (bindingC (rest := tailTokens) ?_)
  firstRule tailTokens
  refine .take ?_
  refine Derivation.call (part := heritageTokens) (ts := [left,privateX,semi,right])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word (t := extendsT) rfl ?_)
    rfl (.word rfl (.take ?_))
  · iterate 2 prefixRule accessTokens leaving [left,privateX,semi,right]
    exact privateAccess (rest := [left,privateX,semi,right]) .done
  · exact Derivation.call (part := [privateX,semi]) (ts := [right])
      (r := ⟨[],_,.always⟩) (.head _) (by simp)
      (singleton privateField (rest := [right]) .done) rfl (.word rfl .done)

/-- With an enclosing private scope the heritage may refer to its #x.
The class's own declaration is unavailable during heritage evaluation. -/
theorem heritage_scope :
    allPrivateIdentifiersValid (root heritageScript) [] = false ∧
    allPrivateIdentifiersValid (root heritageScript) [xName] = true ∧
    SourceCode.check .script {} (root heritageScript) = .error .syntaxError ∧
    SourceCode.check (.eval (some {})) {} (root heritageScript) = .ok () ∧
    ScriptSyntax.scriptBody r {} heritageScript = .error .syntaxError :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def outerScope (n : Nat) : PrivateEnv := .scope .root [⟨n,xName⟩]

theorem eval_uses_outer_scope (n : Nat) (body : BodyCode) (vars lex : EnvId) :
    privateIdentifiersValid (root heritageScript) (some (outerScope n)) = true ∧
    privateIdentifiersValid (root heritageScript) none = false ∧
    evalDeclarationInstantiation r (root heritageScript) body vars lex none true false =
      .raise .syntaxError := ⟨rfl,rfl,rfl⟩

/-- An inner declaration with the same spelling selects the inner
identity in both the declaration and the property reference. -/
theorem private_resolution (δ : Dispatch) (h : Heap) (ctx : ExecutionContext) (rest : ContextStack)
    (outer inner : Nat) (base : Value)
    (stack : h.contexts = ctx :: rest)
    (env : ctx.privateEnv = some (.scope (outerScope outer) [⟨inner,xName⟩])) :
    Runs δ h (MethodName.privateIdentifier xName).evaluate h (.ok (.inr ⟨inner,xName⟩)) ∧
    Runs δ h (makePrivateReference base xName) h
      (.ok ⟨.property base (.inr ⟨inner,xName⟩) none,true⟩) := by
  constructor
  · refine .step .contexts ?_
    simp only [Program.bind,stack]
    refine .step .resolve ?_
    simp only [Program.bind,env]
    exact .done
  · refine .step .contexts ?_
    simp only [Program.bind,stack]
    refine .step .resolve ?_
    simp only [Program.bind,env]
    exact .step .resolve (.step .resolve .done)

end Checks.ClassAudit
