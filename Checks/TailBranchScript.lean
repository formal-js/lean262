import Checks.TailBranchLex
import Ecma262.Grammar.TokenAudit.FastString
import Ecma262.Runtime.Tail.Query

namespace Checks.TailBranch.Script
open Ecma262 Grammar Runtime ASI TokenAudit
open Checks.ClassSyntax (MatchNT)
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

def strict : Source := [117,115,101,32,115,116,114,105,99,116]
def directive : Token := {text := 34::(strict ++ [34])}
def tokens := directive :: semi :: declaration

theorem lexed :
    ∃ gs, Lexed {} .Script [] [] true [] gs (rawTokens tokens) tokens
      (List.replicate tokens.length false) := by
  obtain ⟨gs,later⟩ := Lex.ordinary (t := semi) (ts := declaration)
    (before := [directive]) (by intro g; cases g <;> rfl) rfl rfl
    (Lex.scan .Script [] [directive,semi])
  obtain ⟨step,keep,_⟩ := FastString.plain (c := {}) (g := .initial) (q := 34)
    (text := strict) (rest := rawTokens (semi :: declaration)) (.inl rfl) (by simp [strict])
  obtain ⟨r,t,ctx⟩ := Chart.StableGoal.context {} .Script [] [] true
  exact ⟨_,.emit (inserted := false) ctx (by intro eq; cases eq) step keep later⟩

def letter (p : CodePoint) (allowed : p.val ∉ [34,92,10,13,8232,8233]) :
    MatchNT .DoubleStringCharacter (input [p]) := by
  intro ρ a rest out body more
  refine Derivation.call (part := input [p]) (ts := rest)
    (r := ⟨[],_,.exclude [[34],[92],[10],[13],[8232],[8233]]⟩)
    (.head _) (by simp) ?_ ?_ more
  · prefixRule (input [p]) leaving rest
    exact .char rfl .done
  · change (!([[34],[92],[10],[13],[8232],[8233]] : List (List Nat)).contains [p.val]) = true
    simpa using allowed

def letters (p : CodePoint) (ps : Source) (ok : ∀ q ∈ p :: ps, q.val ∉ [34,92,10,13,8232,8233]) :
    MatchNT .DoubleStringCharacters (input (p :: ps)) := by
  intro ρ a rest out body more
  refine Derivation.call (part := input (p::ps)) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl more
  refine letter p (ok p (.head _)) (rest := input ps ++ rest) ?_
  cases ps with
  | nil => exact .skip .done
  | cons q qs =>
    exact .take (letters q qs (fun x m => ok x (.tail _ m)) (rest := rest) .done)

def literal : MatchNT .LeftHandSideExpression [directive] := by
  intro ρ a rest out body more
  refine Derivation.call (part := [directive]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl more
  iterate 2 prefixRule [directive] leaving rest
  refine Derivation.call (part := [directive]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [directive]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.head _)))) (by simp)
    (.token (t := directive) ?_ .done) rfl .done
  firstRule (input directive.text)
  refine .chars (ps := [34]) (ts := input strict ++ input [34]) rfl (.take ?_)
  exact letters 117 [115,101,32,115,116,114,105,99,116] (by simp; repeat' first | apply And.intro | decide) (rest := input [34])
    (.chars (ps := [34]) (ts := []) rfl .done)

def firstStatement : MatchNT .StatementList [directive,semi] := by
  intro ρ a rest out body more
  refine Derivation.call (part := [directive,semi]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl more
  prefixRule [directive,semi] leaving rest
  refine Derivation.call (part := [directive,semi]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  prefixRule [directive,semi] leaving rest
  refine .look rfl ?_
  refine Derivation.call (part := [directive]) (ts := semi::rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact Checks.CallAudit.rhsExpr literal (rest := semi::rest) .done

def parts (ρ : Env) : Derivation {} (productions {}) ρ
    [.call .LetOrConst [],.call .BindingList [.pass .In,.pass .Yield,.pass .Await,.on .Pattern],
      .word [59]] declaration [] := by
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

theorem liftTree {ρ : Env} (eq : ρ = bindArgs {} (fun _ => false) [.on .In]) :
    Refines {} (.production .LexicalDeclaration declaration ρ (parts ρ).forest) tree.val := by
  subst ρ
  exact tree.property

def parsed : Parse {} .Script [] tokens := by
  firstRule tokens
  refine .take ?_
  firstRule tokens
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine firstStatement (rest := declaration) ?_
  refine Derivation.call (part := declaration) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := declaration) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  prefixRule declaration leaving []
  exact parts _

def refined : { n : Node // Refines {} (root parsed) n } := by
  refine' ⟨?_,?_⟩
  rotate_left
  iterate 2 refine' .production (.cons ?_ .nil); rotate_left
  refine' .production (.cons .unchanged (.cons ?_ .nil))
  rotate_left
  iterate 2 refine' .production (.cons ?_ .nil); rotate_left
  exact liftTree (by funext p; cases p <;> rfl)

def site := [0,0,1,0,0]
def call := [1,0,1,1,0,2,0,0,0,2] ++ List.replicate 17 0
def raw : Source := directive.text ++ [59] ++ Lex.raw

theorem accepted : SourceCode.Accepted .script {} raw refined.val := by
  refine ⟨?_,rfl,FunctionEarlyAudit.expressions rfl rfl⟩
  obtain ⟨gs,lex⟩ := lexed
  exact RefinedText.parsed lex parsed (by
    iterate 18 refine .copy (fun h => Bool.false_ne_true h.1) ?_
    exact .finish) ⟨refined.property,rfl⟩

theorem position :
    Runtime.AnnexC.occurrence refined.val site = some tree.val ∧
    isStrict .script refined.val site = some true ∧
    Tail.isInTailPosition .script refined.val (site ++ call) = true ∧
    Tail.isInTailPosition .script tree.val call = false := ⟨rfl,rfl,rfl,rfl⟩

end Checks.TailBranch.Script
