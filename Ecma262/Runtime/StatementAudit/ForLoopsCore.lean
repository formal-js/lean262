module

public import Ecma262.Runtime.StatementAudit.ForLoopsCore.Body
public import Ecma262.Runtime.StatementAudit.ForLoopsCore.Declaration
public import Ecma262.Runtime.StatementAudit.ForLoopsCore.Resource

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar ASI ScriptSyntax SourceCode LoopAudit
open SourceAgreement.Localization Layouts
open ExpressionCoverage (Input Within core core_typed core_down core_solved valid_script)
open Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {k j nt : NT} {c cfg : Config}
    {path : List Nat} {n x y z : Node} {s : Site} {i : Nat} {legacy : Bool}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}


open Declarations
open ExpressionCoverage.Script (Supply)

/-- Restrict only the statement body. No loop header forms are excluded. -/
def simpleTree (tree : Node) := tree.children.all bodyTest

theorem ready_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ForStatement ∨ k = .ForInOfStatement)
    (clean : Supply r opts n) (test : simpleTree s.tree = true) : Ready r opts n y s k := by
  intro i nt us σ ys pos
  rw [Nat.zero_add]
  have parent : At r opts n s.path k s.tree :=
    ⟨req.occurrence,req.inheritance,Bindings.declarationInput ok req⟩
  obtain ⟨ts,ρ,xs,leaf⟩ := req.production
  have origin := req.original
  have valid := checked ok req kind
  rw [leaf] at origin parent valid pos test
  change xs[i]? = _ at pos
  have mem := List.mem_of_getElem? pos
  have called := loopCalls origin kind _ _ _ _ mem
  have a := parent.down (nt := nt) (by rcases kind with rfl|rfl <;> decide) pos (called.retained rfl)
  have body := List.all_eq_true.mp test _ mem
  have m := loopChild origin kind mem
  simp only [childrenKinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨e,done,_⟩ := clean.typed a.whereIs (by decide) (by decide) a.input (i::s.path) false
    exact ⟨_,done,.expr⟩
  · obtain ⟨e,done,_⟩ := clean.typed a.whereIs (by decide) (by decide) a.input (i::s.path) false
    exact ⟨_,done,.rhs⟩
  · exact initItem ok clean a
  · exact bodyItem clean a body
  · exact variableList ok clean a
  · exact allLexical ok clean a
  · obtain ⟨e,done,data⟩ := clean.typed a.whereIs (by decide) (by decide) a.input (i::s.path) false
    exact ⟨_,done,.ref data.target⟩
  · obtain ⟨pat,done⟩ := (clean _ a.whereIs).pattern a.input (i::s.path)
    exact ⟨_,done,.assign⟩
  · exact bindingItem ok clean a
  · exact declarationItem ok clean a (fun _ => legalNames origin kind valid mem rfl)
  · exact identifierItem ok a

theorem local_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ForStatement ∨ k = .ForInOfStatement)
    (clean : Supply r opts n) (test : simpleTree s.tree = true) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_core ok req kind clean test)

end Ecma262.Runtime.StatementAudit.ForLoops
