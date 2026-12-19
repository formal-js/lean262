import Ecma262.Runtime.SourceAgreement.Localization.ClassElements
import Checks.ClassAudit

namespace Checks.ClassElementSites
open Ecma262 Ecma262.Grammar Ecma262.Runtime.SourceAgreement.Localization
open Checks.ClassSyntax (MatchNT left right semi staticWord privateX staticBlock
  singleton appendElement eqToken)
open Checks.PatternAudit (thisT thisRhs)
open Checks.ASI.SourceCheck (Name longer letter)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def fin : Token := {text := [102,105,110,97,108,108,121]}
def lp : Token := {text := [40]}
def rp : Token := {text := [41]}

def finName : Name fin.text :=
  longer (longer (longer (longer (longer (longer (letter 102 rfl)
    105 rfl) 110 rfl) 97 rfl) 108 rfl) 108 rfl) 121 rfl

/-- The class element 'finally(){}' is legal, even though a statement
list cannot begin with that reserved word. -/
def method : MatchNT .ClassElement [fin,lp,rp,left,right] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [fin,lp,rp,left,right]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [fin,lp,rp,left,right]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [fin]) (ts := lp :: rp :: left :: right :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl ?_)
  · iterate 2 refine Derivation.call (part := [fin]) (ts := lp :: rp :: left :: right :: rest) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact .token (finName .done) .done
  · refine Derivation.call (part := []) (ts := rp :: left :: right :: rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl (.word rfl ?_))
    · exact Derivation.call (part := []) (ts := rp :: left :: right :: rest)
        (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl .done
    · refine Derivation.call (part := []) (ts := right :: rest)
        (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
      exact Derivation.call (part := []) (ts := right :: rest)
        (r := ⟨[],_,.always⟩) (.head _) (by simp) (.skip .done) rfl .done

theorem licensed (matchNT : MatchNT nt ts) (rest : Stream) :
    ∃ env xs, Licensed {} nt env ts rest xs := by
  have d := matchNT (ρ := fun _ => false) (args := []) (rest := rest) .done
  generalize eq : ts ++ rest = stream at d
  cases d with
  | call m e sub check last =>
    cases last
    obtain rfl := List.append_cancel_right eq
    exact ⟨_,_,_,m,e,check,sub,rfl⟩

theorem itemStart_fails : ¬Statements.ItemStart .ClassElement := by
  intro start
  obtain ⟨_,_,h⟩ := licensed method []
  exact start h fin _ rfl rfl

theorem method_before_field (h : Licensed {} .ClassElement env ts suffix xs)
    (stream : ts ++ suffix = [fin,lp,rp,left,right,privateX,semi]) :
    ts = [fin,lp,rp,left,right] ∧ suffix = [privateX,semi] := by
  obtain ⟨_,_,p⟩ := licensed method [privateX,semi]
  exact ClassElements.prefix_unique h p stream


def empty : MatchNT .ClassElement [semi] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp)
    (.word rfl .done) rfl next

def initialized : MatchNT .ClassElement [privateX,eqToken,thisT,semi] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [privateX,eqToken,thisT,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  refine Derivation.call (part := [privateX,eqToken,thisT]) (ts := semi :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := [privateX]) (ts := eqToken :: thisT :: semi :: rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) (.token ?_ .done) rfl (.take ?_)
  · refine Derivation.call (part := input privateX.text) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [35]) (ts := input [120]) rfl ?_) rfl .done
    exact letter 120 rfl .done
  · exact Derivation.call (part := [eqToken,thisT]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word rfl (thisRhs (rest := semi :: rest) .done)) rfl .done

def allTokens := privateX :: eqToken :: thisT :: semi :: (Checks.ClassAudit.keyTokens ++
    [semi,semi,fin,lp,rp,left,right,staticWord,left,right])

def mixed : MatchNT .ClassElementList allTokens :=
  appendElement (appendElement (appendElement
    (appendElement (singleton initialized) Checks.ClassAudit.computedField) empty) method) staticBlock

theorem mixed_layout (rest : Stream) :
    ∃ env xs, Licensed {} .ClassElementList env allTokens rest xs ∧
      ∀ ys, Licensed {} .ClassElementList env allTokens rest ys →
        ys.map tag = xs.map tag ∧ ys.map width = xs.map width := by
  obtain ⟨env,xs,p⟩ := licensed mixed rest
  exact ⟨env,xs,p,fun _ q => ClassElements.stable q p⟩

example : ¬Reachable.Diverges c w .ClassElementList := ClassElements.excludes



open Statements

theorem mixed_widths (h : Licensed {} .ClassElementList env allTokens rest xs) :
    xs.map width = [16,3] := by
  have rows : Layouts.rows {} .ClassElementList =
      listRows .ClassElementList .ClassElement [.pass .Yield,.pass .Await] := rfl
  obtain ⟨k,ks,p,_,eq⟩ := segment h rfl rows
  obtain ⟨_,_,b⟩ := licensed staticBlock ([] ++ rest)
  obtain ⟨_,_,m⟩ := licensed method ([staticWord,left,right] ++ rest)
  obtain ⟨_,_,e⟩ := licensed empty ([fin,lp,rp,left,right,staticWord,left,right] ++ rest)
  obtain ⟨_,_,f⟩ := licensed Checks.ClassAudit.computedField
    ([semi,fin,lp,rp,left,right,staticWord,left,right] ++ rest)
  obtain ⟨_,_,i⟩ := licensed initialized
    ((Checks.ClassAudit.keyTokens ++ [semi,semi,fin,lp,rp,left,right,staticWord,left,right]) ++ rest)
  have other : Segments {} .ClassElement rest allTokens [3,5,1,6,4] :=
    Segments.more i (Segments.more (ts := Checks.ClassAudit.keyTokens ++ [semi])
      (us := [semi,fin,lp,rp,left,right,staticWord,left,right]) f (.more e (.more m (.more b .nil))))
  obtain ⟨rfl,rfl⟩ := List.cons.inj (ClassElements.widths p other)
  exact eq

end Checks.ClassElementSites
