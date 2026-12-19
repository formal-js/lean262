import Checks.TailBranchScript

namespace Checks.ScriptBranch
open Ecma262 Grammar Runtime TokenAudit
open ASI (Lexed RefinedText)
open Checks.ClassSyntax (MatchNT)
open Checks.TailBranch (keyword nameF eqTok semi x F question lp rp arrow colon minus big
  argument source conditionalTokens bindingTokens declaration bindingF asArrow fallback callTokens)
open Checks.TailBranch.Script (directive strict firstStatement)
open Checks.TailBranch.Lex (Here ordinary emit separator ScanFrom number keep)
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

def sourceText : Source :=
  "\"use strict\";const F=x=>x?F(x-1n):x;F(x);".toList.map fun c =>
    ⟨c.val.toNat,by have := c.valid; omega⟩
def suffix := [F,lp,x,rp,semi]
def initial := directive :: semi :: declaration
def tokens := initial ++ suffix

theorem questionHere : Here question (rawTokens (callTokens ++ [colon,x,semi] ++ suffix)) := by
  intro g
  have guard := FastPunctuation.safe (p := 63) (g := g)
    (tail := rawTokens (callTokens ++ [colon,x,semi] ++ suffix)) (by decide) (by cases g <;> rfl)
  exact ⟨FastPunctuation.longest guard (fun h => by cases h.2) (by decide),
    FastPunctuation.keep guard⟩

theorem scan :
    ScanFrom .Script [] [directive] [] (rawTokens (semi::declaration ++ suffix))
      (semi::declaration ++ suffix) := by
  refine ordinary (t := semi) (by intro g; cases g <;> rfl) rfl rfl ?_
  refine ordinary (t := keyword) (by intro g; cases g <;> rfl) rfl rfl ?_
  refine separator (src := nameF.text ++ rawTokens (eqTok::source ++ [semi] ++ suffix)) ?_
  refine emit (t := nameF) (fun g => FunctionEarlyAudit.Scanner.item (t := nameF)
    (by cases g <;> rfl)) rfl ?_
  iterate 4 refine ordinary (by intro g; cases g <;> rfl) rfl rfl ?_
  refine emit (t := question) questionHere rfl ?_
  iterate 4 refine ordinary (by intro g; cases g <;> rfl) rfl rfl ?_
  refine emit (t := big) (ts := [rp,colon,x,semi] ++ suffix)
    (fun g => ⟨number g [58,120,59,70,40,120,41,59],keep⟩) rfl ?_
  iterate 9 refine ordinary (by intro g; cases g <;> rfl) rfl rfl ?_
  exact ⟨[],.eof (.inl rfl)⟩

theorem lexed :
    ∃ gs, Lexed {} .Script [] [] true [] gs sourceText tokens
      (List.replicate tokens.length false) := by
  obtain ⟨gs,later⟩ := scan
  obtain ⟨step,keep,_⟩ := FastString.plain (c := {}) (g := .initial) (q := 34)
    (text := strict) (rest := rawTokens (semi::declaration ++ suffix)) (.inl rfl) (by simp [strict])
  obtain ⟨r,t,ctx⟩ := Chart.StableGoal.context {} .Script [] [] true
  exact ⟨_,.emit (inserted := false) ctx (by intro eq; cases eq) step keep later⟩

def args : MatchNT .Arguments [lp,x,rp] := by
  intro ρ pars rest out body next
  refine Derivation.call (part := [lp,x,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := lp) rfl ?_) rfl next
  exact Derivation.call (part := [x]) (ts := rp :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (fallback (rest := rp :: rest) .done) rfl (.skip (.word rfl .done))

def lhs : MatchNT .LeftHandSideExpression [F,lp,x,rp] := by
  intro ρ a rest out body next
  refine Derivation.call (part := [F,lp,x,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  iterate 2 prefixRule [F,lp,x,rp] leaving rest
  exact TailBranch.select true (rest := lp :: x :: rp :: rest) (args (rest := rest) .done)

def callMember (env : Env) : Parse {} .CallMemberExpression (arrowArgs env) [F,lp,x,rp] := by
  prefixRule [F,lp,x,rp] leaving []
  exact TailBranch.select true (rest := [lp,x,rp]) (args (rest := []) .done)

def last : MatchNT .StatementListItem suffix := by
  intro ρ a rest out body more
  refine Derivation.call (part := suffix) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl more
  refine Derivation.call (part := suffix) (ts := rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  prefixRule suffix leaving rest
  refine .look rfl ?_
  refine Derivation.call (part := [F,lp,x,rp]) (ts := semi::rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact Checks.CallAudit.rhsExpr lhs (rest := semi::rest) .done

def parsed : Parse {} .Script [] tokens := by
  firstRule tokens
  refine .take ?_
  firstRule tokens
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := initial) (ts := suffix) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (last (rest := []) .done)
  refine firstStatement (rest := declaration ++ suffix) ?_
  refine Derivation.call (part := declaration) (ts := suffix) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := declaration) (ts := suffix) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  prefixRule declaration leaving suffix
  refine Derivation.call (part := [keyword]) (ts := bindingTokens ++ semi :: suffix)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp)
    (.word (t := keyword) rfl .done) rfl ?_
  refine Derivation.call (part := bindingTokens) (ts := semi :: suffix) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
  prefixRule bindingTokens leaving (semi :: suffix)
  refine bindingF (rest := eqTok :: source ++ semi :: suffix) (.take ?_)
  prefixRule (eqTok :: source) leaving (semi :: suffix)
  refine .word (t := eqTok) rfl ?_
  exact Derivation.call (part := source) (ts := semi::suffix) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (asArrow (rest := semi::suffix) .done) rfl .done

def refined : {n : Node // Refines {} (root parsed) n} := by
  refine' ⟨?_,?_⟩
  rotate_left
  iterate 2 refine' .production (.cons ?_ .nil); rotate_left
  refine' .production (.cons ?_ (.cons ?_ .nil))
  rotate_left
  · refine' .production (.cons .unchanged (.cons ?_ .nil)); rotate_left
    iterate 2 refine' .production (.cons ?_ .nil); rotate_left
    refine' .production (.cons .unchanged (.cons ?_ (.cons .unchanged .nil))); rotate_left
    refine' .production (.cons ?_ .nil); rotate_left
    iterate 2 refine' .production (.cons .unchanged (.cons ?_ .nil)); rotate_left
    refine' .production (.cons ?_ .nil); rotate_left
    refine' .production (.cons .unchanged (.cons .unchanged (.cons ?_ .nil))); rotate_left
    iterate 3 refine' .production (.cons ?_ .nil); rotate_left
    refine' .production (.cons .unchanged (.cons .unchanged
      (.cons ?_ (.cons .unchanged (.cons .unchanged .nil))))); rotate_left
    iterate 17 refine' .production (.cons ?_ .nil); rotate_left
    exact .callMember _ rfl (TailBranch.callMember _) .unchanged
  rotate_left
  · iterate 2 refine' .production (.cons ?_ .nil); rotate_left
    refine' .production (.cons ?_ (.cons .unchanged .nil)); rotate_left
    iterate 18 refine' .production (.cons ?_ .nil); rotate_left
    exact .callMember _ rfl (callMember _) .unchanged

theorem accepted : SourceCode.Accepted .script {} sourceText refined.val := by
  refine ⟨?_,rfl,FunctionEarlyAudit.expressions rfl rfl⟩
  obtain ⟨gs,lex⟩ := lexed
  exact RefinedText.parsed lex parsed (by
    iterate 23 refine .copy (fun h => Bool.false_ne_true h.1) ?_
    exact .finish) ⟨refined.property,rfl⟩

def declarationSite := [0,0,0,1,0,0]
def recursiveSite := declarationSite ++ TailBranch.Script.call
def outerCall := [0,0,1] ++ List.replicate 21 0

theorem tail_positions :
    Tail.isInTailPosition .script refined.val recursiveSite = true ∧
    (Runtime.AnnexC.occurrence refined.val outerCall).bind Node.symbol = some NT.CallExpression ∧
    Tail.isInTailPosition .script refined.val outerCall = false := ⟨rfl,rfl,rfl⟩

end Checks.ScriptBranch
