import Ecma262.Runtime.ModuleCoverage.Classes
import Checks.ModuleFunctions

namespace Checks.ModuleClasses
open Ecma262 Grammar SourceCode Runtime ScriptSyntax
open Checks.ModuleSyntax (cfg kwExport kwDefault kwClass nameX identifierToken)
open Checks.ClassSyntax (binding className semi)
open Checks.Generators (lp rp lb rb)
open Checks.ModuleFunctions (Position)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def elementName {ρ args rest out body} (next : Derivation cfg (productions cfg) ρ body rest out) :
    Derivation cfg (productions cfg) ρ (.call .ClassElementName args :: body) (nameX :: rest) out := by
  refine Derivation.call (part := [nameX]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  iterate 2 prefixRule [nameX] leaving rest
  exact .token (t := nameX) (identifierToken _) .done

def methodTokens := [nameX,lp,rp,lb,rb]
def members := [nameX,semi] ++ methodTokens
def braces := lb :: members ++ [rb]

def method (ρ : Env) (args : List Argument) :
    Derivation cfg (productions cfg) ρ [.call .ClassElement args] (methodTokens ++ [rb]) [rb] := by
  iterate 2 prefixRule methodTokens leaving [rb]
  refine elementName (rest := [lp,rp,lb,rb,rb]) (.word (t := lp) rfl ?_)
  refine Derivation.call (part := []) (ts := [rp,lb,rb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl (.word rfl ?_))
  · prefixRule [] leaving [rp,lb,rb,rb]
    exact .done
  refine Derivation.call (part := []) (ts := [rb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [] leaving [rb,rb]
  exact .skip .done

/-- A field and method can legally have the same public key. -/
def tail (ρ : Env) (args : List Argument) :
    Derivation cfg (productions cfg) ρ [.call .ClassTail args] (braces ++ []) [] := by
  firstRule braces
  refine .skip (.word (t := lb) rfl (.take ?_))
  refine Derivation.call (part := members) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  refine Derivation.call (part := members) (ts := [rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [nameX,semi]) (ts := methodTokens ++ [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (method _ _)
  refine Derivation.call (part := [nameX,semi]) (ts := methodTokens ++ [rb]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  exact Derivation.call (part := [nameX]) (ts := semi :: methodTokens ++ [rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (elementName (rest := semi :: methodTokens ++ [rb]) (.skip .done)) rfl (.word rfl .done)

def tokens (named : Bool) := kwClass :: ((if named then [binding] else []) ++ braces)
def stream (pos : Position) := pos.header ++ tokens pos.named

def declaration (ρ : Env) (args : List Argument) :
    Derivation cfg (productions cfg) ρ [.call .Declaration args] (tokens true ++ []) [] := by
  refine Derivation.call (part := tokens true) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule (tokens true)
  exact .word (t := kwClass) rfl (Checks.ModuleFunctions.bind (rest := braces ++ []) (tail _ _))

def exported (named : Bool) (ρ : Env) :
    Derivation cfg (productions cfg) ρ [.call .ExportDeclaration []]
      (([kwExport,kwDefault] ++ tokens named) ++ []) [] := by
  refine Derivation.call (part := [kwExport,kwDefault] ++ tokens named) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (by simp) (.word (t := kwExport) rfl (.word (t := kwDefault) rfl ?_)) rfl .done
  cases named
  · exact Derivation.call (part := tokens false) (ts := []) (r := ⟨[(.Default,true)],_,.always⟩)
      (.tail _ (.head _)) (by simp; rfl) (.word rfl (tail _ _)) rfl .done
  · firstRule (tokens true)
    exact .word (t := kwClass) rfl (Checks.ModuleFunctions.bind (rest := braces ++ []) (tail _ _))

def parsed (pos : Position) : Parse cfg .Module [] (stream pos) := by
  unfold Parse
  rw [← List.append_nil (stream pos)]
  firstRule (stream pos)
  refine .take ?_
  iterate 2 firstRule (stream pos)
  cases pos
  · refine Derivation.call (part := tokens true) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    exact Derivation.call (part := tokens true) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (declaration _ _) rfl .done
  all_goals
    refine Derivation.call (part := stream _) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
  · exact Derivation.call (part := stream .direct) (ts := []) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp)
      (.word (t := kwExport) rfl (.look rfl (declaration _ _))) rfl .done
  · exact exported true _
  · exact exported false _

def tree (pos : Position) := root (parsed pos)

theorem classified (pos : Position) :
    (ModuleBody.items (tree pos)).all ModuleCoverage.Classes.supported = true ∧
    ModuleCoverage.Operands.covers (tree pos) = true ∧
    SourceCode.check .module {} (tree pos) = .ok () ∧
    moduleSyntax (tree pos) = .ok pos.entries := by
  cases pos <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Exactly one lexical declaration reaches environment instantiation.
The named default has a second *static* name, and its external export
refers to the source name. -/
theorem compiled (r : Realm) (pos : Position) :
    ∃ run, ModuleBody.compile r (tree pos) =
      .ok ⟨pos.entries,[.lexical [pos.localName] false],[],run⟩ := by
  cases pos <;> exact ⟨_,rfl⟩

theorem support (r : Realm) (pos : Position) {src : Source}
    (text : ASI.RefinedText cfg .Module [] src (tree pos)) :
    ModuleCoverage.localSupport {r with browser := false} {} (tree pos) := by
  obtain ⟨items,cover,checked,_⟩ := classified pos
  have ok : Accepted .module {} src (tree pos) := by
    refine ⟨text,checked,?_,SourceSuccess.pattern_coverage ?_⟩
    · cases pos <;> rfl
    intro lit h
    cases pos <;> change lit ∈ ([] : List Node) at h <;> cases h
  intro articles doc a i member
  have mem : a ∈ articles := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
  exact ModuleCoverage.Classes.ready (src := src) ok doc member cover
    (List.all_eq_true.mp items _ (doc.items.symm ▸ List.mem_map_of_mem mem))

end Checks.ModuleClasses
