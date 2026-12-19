import Ecma262.Runtime.StatementAudit.SwitchCore
import Checks.SwitchAudit
import Checks.BlocksCore

namespace Checks.SwitchCore
open Ecma262 Ecma262.Runtime Ecma262.Grammar StatementAudit SourceCode ScriptSyntax
open Checks.ClassSyntax (MatchNT binding bindingC left right semi)
open Checks.SwitchAudit (kw caseT spaced spacedExpr defT colon)
open Checks.LoopAudit (falseExpr letT decl)
open Checks.ASI (lp rp falsity)
open Checks.BlocksCore (single append nest)
open Checks.BodiesCore (exit next expression pause)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {xs ys : Grammar.Stream}

def lexical : MatchNT .StatementList [letT,binding,semi] := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := [letT,binding,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  refine Derivation.call (part := [letT,binding,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [letT,binding,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  exact decl (rest := rest) .done

def varT : Token := {text := [118,97,114]}

def varC : MatchNT .Statement [varT,binding,semi] := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := [varT,binding,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl more
  prefixRule [varT,binding,semi] leaving rest
  refine .word rfl ?_
  refine Derivation.call (part := [binding]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [binding] leaving (semi :: rest)
  exact bindingC (rest := semi :: rest) (.skip .done)

def fallback (body : MatchNT .StatementList xs) : MatchNT .DefaultClause (defT :: colon :: xs) := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := defT :: colon :: xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  exact .word rfl (.word rfl (.take (body (rest := rest) .done)))

def group (body : MatchNT .StatementList ys) :
    MatchNT .CaseClauses (caseT :: spaced :: colon :: ys) := by
  intro ρ args rest out suffix more
  refine Derivation.call (part := caseT :: spaced :: colon :: ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  prefixRule (caseT :: spaced :: colon :: ys) leaving rest
  exact .word rfl (spacedExpr (rest := colon :: (ys ++ rest))
    (.word rfl (.take (body (rest := rest) .done))))

def tailTokens (xs ys : Grammar.Stream) :=
    [left,caseT,spaced,colon,defT,colon] ++ xs ++ [caseT,spaced,colon] ++ ys ++ [right]

/-- The first selector matches and falls through default into the last case. -/
def sample (a : MatchNT .StatementList xs) (b : MatchNT .StatementList ys) :
    Parse {} .SwitchStatement [] ([kw,lp,falsity,rp] ++ tailTokens xs ys) := by
  unfold Parse
  rw [← List.append_nil ([kw,lp,falsity,rp] ++ tailTokens xs ys)]
  firstRule ([kw,lp,falsity,rp] ++ tailTokens xs ys)
  refine .word rfl (.word rfl (falseExpr (rest := rp :: (tailTokens xs ys ++ [])) (.word rfl ?_)))
  refine Derivation.call (part := tailTokens xs ys) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  simp only [tailTokens,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
  exact .word rfl (.take (Checks.SwitchAudit.single
    (rest := defT :: colon :: (xs ++ (caseT :: spaced :: colon :: (ys ++ [right]))))
    (fallback a (rest := caseT :: spaced :: colon :: (ys ++ [right]))
      (.take (group b (rest := [right]) (.word rfl .done))))))

def fallThrough := sample (append lexical (nest (single pause))) (append (single expression) exit)
def conflict := sample lexical (single varC)
def duplicate := sample lexical lexical
def badJump := sample (single expression) (single next)

theorem structural :
    Switch.simpleTree (root fallThrough) = true ∧ Switch.simpleTree (root conflict) = true ∧
    Switch.simpleTree (root duplicate) = true ∧ Switch.simpleTree (root badJump) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls : validLabelsFor {} (root fallThrough) = true ∧
    validLabelsFor {} (root badJump) = false := ⟨rfl,rfl⟩

theorem sharedScope :
    validStatements {} false false (root fallThrough) = .ok () ∧
    validStatements {} false false (root conflict) = .error .syntaxError ∧
    validStatements {} false false (root duplicate) = .error .syntaxError := ⟨rfl,rfl,rfl⟩

theorem accepted_site {r : Realm} {opts : Options} {s : Site} {n y : Node}
    (ok : Accepted .script (sourceFeatures r opts) src n) (req : Request r n y s .SwitchStatement)
    (clean : ExpressionCoverage.Script.Supply r opts n) (leaf : s.tree = root fallThrough) :
    Local r opts (config r (base r) n) y s :=
  Switch.local_core ok req clean (by rw [leaf];exact structural.1)

def hoisted := sample (single varC) (single exit)

def exported (r : Realm) (x : Node) : Option (List JSString × List JSString × Bool × Bool) :=
  match translateBody r {} {} x with
  | .ok (.body b) =>
    some (blockNames b,b.variables.flatMap IR.VarDecl.names,b.freeBreak,b.freeContinue)
  | _ => none

/-- Neither the lexical binding nor the switch-local break escapes.
A var binding still belongs to the outer variable environment. -/
theorem scope_exit (r : Realm) :
    exported r (root fallThrough) = some ([],[],false,false) ∧
    exported r (root hoisted) = some ([],[Checks.ClassSyntax.className],false,false) ∧
    translateBody r {} {} (root conflict) = .error .syntaxError ∧
    translateBody r {} {} (root duplicate) = .error .syntaxError := by
  have replace : r = Checks.SwitchAudit.withBrowser r r.browser := rfl
  rw [replace]
  generalize r.browser = b
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

def shadow := sample lexical (single (nest lexical))
def nestedConflict := sample lexical (single (nest (single varC)))

theorem nested_shapes :
    Switch.simpleTree (root shadow) = true ∧
    Switch.simpleTree (root nestedConflict) = true := ⟨rfl,rfl⟩

/-- A nested lexical binding can shadow the switch binding. A nested
var crosses the block boundary and still conflicts with it. -/
theorem nested_scope (r : Realm) :
    validStatements {} false false (root shadow) = .ok () ∧
    validStatements {} false false (root nestedConflict) = .error .syntaxError ∧
    exported r (root shadow) = some ([],[],false,false) ∧
    translateBody r {} {} (root nestedConflict) = .error .syntaxError := by
  refine ⟨rfl,rfl,?_⟩
  have replace : r = Checks.SwitchAudit.withBrowser r r.browser := rfl
  rw [replace]
  generalize r.browser = b
  cases b <;> exact ⟨rfl,rfl⟩

end Checks.SwitchCore
