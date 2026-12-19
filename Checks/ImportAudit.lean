import Ecma262.Runtime.ImportAudit
import Checks.ModuleSyntax

namespace Checks.ImportAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime Checks.ModuleSyntax
open Ecma262.Runtime.ImportAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def point (useP : Bool) : Ecma262.CodePoint := if useP then 112 else 120
def name (useP : Bool) : Token := ⟨[point useP],false,[32]⟩

def ident (u : Bool) (env : Env) :
    Derivation cfg (productions cfg) env [.call .IdentifierName []] (input (name u).text) [] := by
  refine Derivation.call (part := input [point u]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [point u]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [point u]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [point u]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char (p := point u) (by cases u <;> rfl) .done) rfl .done

def binding (u : Bool) (env : Env) (rest : Stream) :
    Derivation cfg (productions cfg) env [.call .ImportedBinding []] (name u :: rest) rest := by
  refine Derivation.call (part := [name u]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := [name u]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := [name u]) (ts := rest) (r := ⟨[],_,_⟩)
    (.head _) (by simp) (.token (t := name u) (ident u _) .done) (by cases u <;> rfl) .done

def attrs (dup : Bool) :=
  [kwWith,braceLeft,name dup,colon,literal,comma,literal,colon,literal,comma,braceRight]

def withAttrs (dup : Bool) {env : Env} (rest : Stream) {out : Stream} {atoms : List Atom}
    (k : Derivation cfg (productions cfg) env atoms rest out) :
    Derivation cfg (productions cfg) env (.call .WithClause [] :: atoms) (attrs dup ++ rest) out := by
  refine Derivation.call (part := attrs dup) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := kwWith) rfl (.word (t := braceLeft) rfl ?_)) rfl k
  refine Derivation.call (part := [name dup,colon,literal,comma,literal,colon,literal])
    (ts := comma :: braceRight :: rest) (r := ⟨[],_,.always⟩) (.tail _ (.head _))
    (by simp) ?_ rfl (.take (.word (t := comma) rfl (.word (t := braceRight) rfl .done)))
  refine Derivation.call (part := [name dup])
    (ts := [colon,literal,comma,literal,colon,literal,comma,braceRight] ++ rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := name dup) (ident dup _) .done) rfl
    (.word (t := colon) rfl (.token (t := literal) (stringToken _) (.word (t := comma) rfl ?_)))
  refine Derivation.call (part := [literal,colon,literal]) (ts := comma :: braceRight :: rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := [literal]) (ts := [colon,literal,comma,braceRight] ++ rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp)
    (.token (t := literal) (stringToken _) .done) rfl
    (.word (t := colon) rfl (.token (t := literal) (stringToken _) .done))

def group (ns u : Bool) : Stream := if ns then [star,kwAs,name u]
  else [braceLeft,literal,kwAs,name u,comma,braceRight]
def pair (ns u : Bool) := nameX :: comma :: group ns u

def clausePair (ns u dup : Bool) {env : Env} {out : Stream} {atoms : List Atom}
    (k : Derivation cfg (productions cfg) env atoms (kwFrom :: literal :: (attrs dup ++ [semi])) out) :
    Derivation cfg (productions cfg) env (.call .ImportClause [] :: atoms) ((pair ns u ++ (kwFrom :: literal :: (attrs dup ++ [semi]))) ++ []) out := by
  let rest := kwFrom :: literal :: (attrs dup ++ [semi])
  cases ns
  · refine Derivation.call (part := pair false u) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl k
    refine Derivation.call (part := [nameX]) (ts := comma :: (group false u ++ rest))
      (r := ⟨[],_,.always⟩) (.head _) (by simp) (binding false _ _) rfl (.word (t := comma) rfl ?_)
    refine Derivation.call (part := group false u) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) (.word (t := braceLeft) rfl ?_) rfl .done
    refine Derivation.call (part := [literal,kwAs,name u]) (ts := comma :: braceRight :: rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl
      (.take (.word (t := comma) rfl (.word (t := braceRight) rfl .done)))
    refine Derivation.call (part := [literal,kwAs,name u]) (ts := comma :: braceRight :: rest)
      (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
    exact Derivation.call (part := [literal]) (ts := kwAs :: name u :: comma :: braceRight :: rest)
      (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp)
      (.token (t := literal) (stringToken _) .done) rfl (.word (t := kwAs) rfl (binding u _ _))
  · refine Derivation.call (part := pair true u) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl k
    refine Derivation.call (part := [nameX]) (ts := comma :: (group true u ++ rest))
      (r := ⟨[],_,.always⟩) (.head _) (by simp) (binding false _ _) rfl (.word (t := comma) rfl ?_)
    exact Derivation.call (part := group true u) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word (t := star) rfl (.word (t := kwAs) rfl (binding u _ _))) rfl .done

def stream (ns u dup : Bool) := kwImport :: (pair ns u ++ (kwFrom :: literal :: (attrs dup ++ [semi])))

def item (ns u dup : Bool) (env : Env) :
  Derivation cfg (productions cfg) env [.call .ModuleItem []] (stream ns u dup ++ []) [] := by
  refine Derivation.call (part := stream ns u dup) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := stream ns u dup) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := kwImport) rfl ?_) rfl .done
  refine clausePair ns u dup ?_
  refine Derivation.call (part := [kwFrom,literal]) (ts := attrs dup ++ [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := kwFrom) rfl ?_) rfl
    (.take (withAttrs dup [semi] (.word (t := semi) rfl .done)))
  exact Derivation.call (part := [literal]) (ts := attrs dup ++ [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := literal) (stringToken _) .done) rfl .done

def parse (ns u dup : Bool) : Parse cfg .Module [] (stream ns u dup ++ []) := by
  refine Derivation.call (part := stream ns u dup) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take ?_) rfl .done
  refine Derivation.call (part := stream ns u dup) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := stream ns u dup) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (item ns u dup _) rfl .done

def result (ns u : Bool) (attrs : List ImportAttribute) : ModuleResult Grammar.ModuleSyntax := do
  let q ← (do
    unless validAttributeKeys attrs do throw .syntaxError
    return ⟨p,attrs⟩ : ModuleResult ModuleRequest)
  let es := [ImportEntry.mk q (.named moduleDefault) x,
    ⟨q,if ns then .namespaceObject else .named p,if u then p else x⟩]
  unless validImportBindings es do throw .syntaxError
  return {requests := [q],imports := es}

theorem pair_result (ns u dup : Bool) : moduleSyntax (root (parse ns u dup)) =
    result ns u (sortAttributes [⟨if dup then p else x,p⟩,⟨p,p⟩]) := by
  cases ns <;> cases u <;> cases dup <;> rfl

theorem sorted_xp : sortAttributes [⟨x,p⟩,⟨p,p⟩] = [⟨p,p⟩,⟨x,p⟩] := by
  simp [sortAttributes,p,x]
  decide

theorem sorted_pp : sortAttributes [⟨p,p⟩,⟨p,p⟩] = [⟨p,p⟩,⟨p,p⟩] := by
  simp [sortAttributes,p]

def q : ModuleRequest := ⟨p,[⟨p,p⟩,⟨x,p⟩]⟩

def expected (ns : Bool) : Grammar.ModuleSyntax :=
  { requests := [q]
    imports := [⟨q,.named moduleDefault,x⟩,⟨q,if ns then .namespaceObject else .named p,p⟩] }

/-- import x, {"p" as p,} from "p" with {x:"p","p":"p",};
    import x, * as p from "p" with {x:"p","p":"p",}; -/
theorem sorted_pair (ns : Bool) : moduleSyntax (root (parse ns true false)) = .ok (expected ns) := by
  rw [pair_result]; simp only [Bool.false_eq_true,ite_false,sorted_xp]; cases ns <;> rfl

theorem duplicate_target (ns : Bool) :
    moduleSyntax (root (parse ns false false)) = .error .syntaxError := by
  rw [pair_result]; simp only [Bool.false_eq_true,ite_false,sorted_xp]; cases ns <;> rfl

/-- The key p and the quoted key "p" collide after decoding. -/
theorem duplicate_key (ns : Bool) :
    moduleSyntax (root (parse ns true true)) = .error .syntaxError := by
  rw [pair_result]; simp only [ite_true,sorted_pp]; rfl

theorem check (ns u dup : Bool) :
    SourceCode.check .module {} (root (parse ns u dup)) =
      if u && !dup then .ok () else .error .syntaxError := by
  have step : SourceCode.check .module {} (root (parse ns u dup)) =
      SourceCode.checkTopLevel .module (root (parse ns u dup)) := by
    cases ns <;> cases u <;> cases dup <;> rfl
  rw [step]
  unfold SourceCode.checkTopLevel
  cases ns <;> cases u <;> cases dup <;>
    simp only [pair_result,Bool.false_eq_true,ite_false,ite_true,sorted_xp,sorted_pp] <;> rfl

theorem compiled (ns : Bool) (r : Realm) (opts : ScriptSyntax.Options) :
    let tree := root (parse ns true false)
    ModuleBody.compile r tree opts = .ok (code r tree (expected ns)) := by
  dsimp only
  obtain ⟨rs,form⟩ := generated (parse ns true false)
  have only : Only (root (parse ns true false)) := by
    cases ns
    all_goals
      intro n mem
      cases mem with
      | head => exact ⟨⟨_,_,_⟩,rfl⟩
      | tail _ more => cases more
  have valid : SourceCode.checkTopLevel .module (root (parse ns true false)) = .ok () := by
    have ok := check ns true false
    cases ns <;> exact ok
  obtain ⟨m,eq,done⟩ := form.compile only valid r opts
  rw [sorted_pair] at eq
  cases eq
  exact done

end Checks.ImportAudit
