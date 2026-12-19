import Ecma262.Runtime.ModuleCoverage.Functions.Parameters
import Checks.ModuleFunctions

namespace Checks.ModuleFunctionParameters
open Ecma262 Grammar SourceCode
open Ecma262.Runtime hiding comma
open Checks.ModuleSyntax (cfg kwExport kwDefault)
open Checks.ModuleFunctions (bind code asyncToken)
open Checks.Generators (fn star lp rp lb rb)
open Checks.ClassSyntax (binding className)
open Checks.ParameterErrors (comma dots)
open Checks.PatternAudit (spacedThis)
open Checks.HoistableReturns (statements)
open Runtime.ModuleCoverage

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def eq : Token := {text := [61]}
def left : Token := {text := [91]}
def right : Token := {text := [93]}

abbrev MatchNT (k : NT) (tokens : Grammar.Stream) :=
  ∀ {ρ args rest out body}, Derivation cfg (productions cfg) ρ body rest out →
    Derivation cfg (productions cfg) ρ (.call k args :: body) (tokens ++ rest) out

def init : MatchNT .Initializer [eq,spacedThis] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [eq,spacedThis]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := eq) rfl ?_) rfl next
  iterate 20 prefixRule [spacedThis] leaving rest
  exact .word (t := spacedThis) rfl .done

def first : MatchNT .FormalParameterList [binding,eq,spacedThis] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [binding,eq,spacedThis]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 3 prefixRule [binding,eq,spacedThis] leaving rest
  exact bind (rest := eq :: spacedThis :: rest) (.take (init (rest := rest) .done))

def second : MatchNT .FormalParameter [lb,rb,eq,spacedThis] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [lb,rb,eq,spacedThis]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [lb,rb,eq,spacedThis]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [lb,rb]) (ts := eq :: spacedThis :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.take (init (rest := rest) .done))
  prefixRule [lb,rb] leaving (eq :: spacedThis :: rest)
  exact .word rfl (.word rfl .done)

def spread : MatchNT .FunctionRestParameter [dots,left,right] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [dots,left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [dots,left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := dots) rfl ?_) rfl .done
  refine Derivation.call (part := [left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule [left,right] leaving rest
  exact .word rfl (.skip (.skip (.word rfl .done)))

def pair := [binding,eq,spacedThis,comma,lb,rb,eq,spacedThis]
def parameters := pair ++ [comma,dots,left,right]

def mixed : MatchNT .FormalParameters parameters := by
  intro ρ args rest out body next
  refine Derivation.call (part := parameters) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl next
  refine Derivation.call (part := pair) (ts := comma :: dots :: left :: right :: rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl
    (.word rfl (spread (rest := rest) .done))
  exact first (rest := comma :: lb :: rb :: eq :: spacedThis :: comma :: dots :: left :: right :: rest)
    (.word rfl (second (rest := comma :: dots :: left :: right :: rest) .done))

def function (named : Bool) :=
  [asyncToken,fn,star] ++ (if named then [binding] else []) ++ [lp] ++ parameters ++
    [rp,lb] ++ statements true ++ [rb]

def stream (named : Bool) := [kwExport,kwDefault] ++ function named

/-- export default async function* [C] (C = this, {} = this, ...[]) {return this;}
with and without the optional function name C. -/
def parsed (named : Bool) : Parse cfg .Module [] (stream named) := by
  unfold Parse
  rw [← List.append_nil (stream named)]
  firstRule (stream named)
  refine .take ?_
  iterate 2 firstRule (stream named)
  refine Derivation.call (part := stream named) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := stream named) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp)
    (.word (t := kwExport) rfl (.word (t := kwDefault) rfl ?_)) rfl .done
  refine Derivation.call (part := function named) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  cases named
  · refine Derivation.call (part := function false) (ts := []) (r := ⟨[(.Default,true)],_,.always⟩)
      (.tail _ (.head _)) ?_ (.word (t := asyncToken) rfl (.noLT rfl
        (.word (t := fn) rfl (.word (t := star) rfl (.word (t := lp) rfl ?_))))) rfl .done
    · intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl
    refine mixed (rest := [rp,lb] ++ statements true ++ [rb]) (.word rfl (.word rfl ?_))
    refine Derivation.call (part := statements true) (ts := [rb])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
    prefixRule (statements true) leaving [rb]
    exact code _ _
  · firstRule (function true)
    refine .word (t := asyncToken) rfl (.noLT rfl (.word (t := fn) rfl (.word (t := star) rfl ?_)))
    refine bind (rest := [lp] ++ parameters ++ [rp,lb] ++ statements true ++ [rb])
      (.word (t := lp) rfl ?_)
    refine mixed (rest := [rp,lb] ++ statements true ++ [rb]) (.word rfl (.word rfl ?_))
    refine Derivation.call (part := statements true) (ts := [rb])
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl (.word rfl .done)
    prefixRule (statements true) leaving [rb]
    exact code _ _

def tree (named : Bool) := root (parsed named)

theorem supported (named : Bool) :
    (ModuleBody.items (tree named)).all Functions.Parameters.supported = true ∧
    Operands.covers (tree named) = true ∧
    SourceCode.check .module {} (tree named) = .ok () := by
  cases named <;> exact ⟨rfl,rfl,rfl⟩

theorem extends_fragment (named : Bool) :
    (ModuleBody.items (tree named)).all Functions.supported = false ∧
    (ModuleBody.items (tree named)).all Functions.Parameters.supported = true := by
  exact ⟨by cases named <;> rfl,(supported named).1⟩

theorem bindings (r : Realm) (named : Bool) :
    let name := if named then className else syntheticDefault
    ∃ create run, ModuleBody.compile r (tree named) =
      .ok ⟨ExportAudit.defaultSyntax name,[.function name create],[],run⟩ := by
  cases named <;> exact ⟨_,_,rfl⟩

theorem translated (r : Realm) (named : Bool) {src : Source}
    (text : ASI.RefinedText cfg .Module [] src (tree named)) :
    localSupport {r with browser := false} {} (tree named) := by
  have ok : Accepted .module {} src (tree named) := by
    refine ⟨text,(supported named).2.2,?_,SourceSuccess.pattern_coverage ?_⟩
    · cases named <;> rfl
    intro lit h
    cases named <;> change lit ∈ ([] : List Node) at h <;> cases h
  intro articles doc article i member
  have mem : article ∈ articles := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  exact Functions.Parameters.ready (src := src) ok doc member
    (Operands.supply ok (supported named).2.1)
    (List.all_eq_true.mp (supported named).1 _ (doc.items.symm ▸ List.mem_map_of_mem mem))

end Checks.ModuleFunctionParameters
