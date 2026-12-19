import Ecma262.Runtime.SourceAgreement.Localization.StatementSites
import Checks.ForOfAudit
import Checks.FunctionDefinitionAudit

namespace Checks.StatementSites
open Ecma262 Ecma262.Grammar Ecma262.Runtime.SourceAgreement.Localization
open Statements Sites
open Checks.ClassSyntax (binding bindingC left right keyword)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def inherits : Token := {text := [101,120,116,101,110,100,115],leading := [32]}
def newWord : Token := {text := [110,101,119],leading := [32]}
def innerClass : Token := {keyword with leading := [32]}
def inner := [innerClass,inherits,left,right,left,right]
def header := keyword :: binding :: inherits :: newWord :: inner
def tokens := header ++ [left,right]

/-- The object literal after extends and the nested class body are
both inside the outer header in class C extends new class extends {} {} {}. -/
def nested (rest : Stream) :
    Derivation {} (productions {}) (fun _ => false) [.call .ClassDeclaration []]
      (tokens ++ rest) rest := by
  refine Derivation.call (part := tokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := keyword) rfl ?_) rfl .done
  refine bindingC (rest := inherits :: newWord :: (inner ++ left :: right :: rest)) ?_
  refine Derivation.call (part := inherits :: newWord :: (inner ++ [left,right])) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := inherits :: newWord :: inner) (ts := left :: right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word (t := inherits) rfl ?_) rfl
    (.word (t := left) rfl (.skip (.word (t := right) rfl .done)))
  refine Derivation.call (part := newWord :: inner) (ts := left :: right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := newWord :: inner) (ts := left :: right :: rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.word (t := newWord) rfl ?_) rfl .done
  iterate 2
    refine Derivation.call (part := inner) (ts := left :: right :: rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := inner) (ts := left :: right :: rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by simp) ?_ rfl .done
  refine Derivation.call (part := inner) (ts := left :: right :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := innerClass) rfl (.skip ?_)) rfl .done
  refine Derivation.call (part := [inherits,left,right,left,right]) (ts := left :: right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := [inherits,left,right]) (ts := left :: right :: left :: right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word (t := inherits) rfl ?_) rfl
    (.word (t := left) rfl (.skip (.word (t := right) rfl .done)))
  iterate 3
    refine Derivation.call (part := [left,right]) (ts := left :: right :: left :: right :: rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [left,right]) (ts := left :: right :: left :: right :: rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  exact Derivation.call (part := [left,right]) (ts := left :: right :: left :: right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) (.word rfl (.word rfl .done)) rfl .done

private theorem license (d : Derivation c (productions c) ρ [.call nt params] (ts ++ rest) rest) :
    ∃ xs, Licensed c nt (bindArgs c ρ params) ts rest xs := by
  generalize h : ts ++ rest = src at d
  cases d with
  | call mem en sub ok done =>
    cases done
    cases List.append_cancel_right h
    exact ⟨_,_,mem,en,ok,sub,rfl⟩

private theorem rootLicense (d : Parse c nt params ts) :
    ∃ xs, Licensed c nt (bindArgs c (fun _ => false) params) ts [] xs :=
  license (by rw [List.append_nil]; exact d)

theorem forcedBoundary (p : Licensed {} .ClassDeclaration env us suffix ys)
    (eq : tokens ++ rest = us ++ suffix) : tokens = us := by
  obtain ⟨_,q⟩ := license (ts := tokens) (nested rest)
  exact (Headers.classShape q).unique (Headers.classShape p) eq

theorem nestedMarker : Headers.walk (Headers.ready (-1)) header = some (Headers.ready 0) ∧
    Headers.walk (Headers.ready (-1)) tokens = none := ⟨rfl,rfl⟩

def dot : Token := {text := [46]}
def optional : Token := {text := [63,46]}
def fn : Token := {text := [102,117,110,99,116,105,111,110]}

theorem qualified : Headers.walk (Headers.ready (-1))
    [keyword,binding,inherits,binding,dot,keyword,optional,fn,dot,newWord,dot,inherits] =
      some (Headers.ready 0) := rfl

theorem functionMarker : Headers.Shaped (Headers.ready (-1)) FunctionDefinitionAudit.namedTokens := by
  obtain ⟨_,p⟩ := rootLicense FunctionDefinitionAudit.ordinary
  exact Headers.functionShape p (.head _)

theorem asyncMarker : Headers.Shaped (Headers.ready (-1)) FunctionDefinitionAudit.defaultTokens := by
  obtain ⟨_,p⟩ := rootLicense FunctionDefinitionAudit.exported
  exact Headers.functionShape p (by decide)

theorem localFor : Iteration.Shape .ForStatement [ASI.forTok,ASI.lp,LoopAudit.letT,binding,
    ClassSyntax.semi,ASI.falsity,ClassSyntax.semi,PatternAudit.thisT,ASI.rp,ClassSyntax.semi] := by
  obtain ⟨_,p⟩ := rootLicense LoopAudit.localFor
  exact Iteration.shape p (by decide)

theorem enumerate : Iteration.Shape .ForInOfStatement ForOfAudit.keysTokens := by
  obtain ⟨_,p⟩ := rootLicense ForOfAudit.keys
  exact Iteration.shape p (by decide)

theorem asyncResource : Iteration.Shape .ForInOfStatement ForOfAudit.asyncTokens := by
  obtain ⟨_,p⟩ := rootLicense ForOfAudit.asyncResource
  exact Iteration.shape p (by decide)

end Checks.StatementSites
