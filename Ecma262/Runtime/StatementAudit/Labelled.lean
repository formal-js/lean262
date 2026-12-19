module

public import Ecma262.Runtime.StatementAudit.LabelledChain

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Labelled
open Grammar ASI ScriptSyntax SourceCode SourceAgreement.Localization
open LabelAudit
variable {kind : LabelAudit.Kind} {tree idNode body : Node}
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs ys : List Node}
    {path : List Nat} {v : Bool}

open Declarations

theorem direct_scope (req : Request r n y s .LabelledStatement) :
    scopes y = scopes s.tree := by
  obtain ⟨_,_,_,_,item⟩ := req.statement (by decide)
  obtain ⟨_,_,_,leaf⟩ := req.production
  rw [item,leaf]
  rfl

theorem declaration_allowed (ok : Accepted .script (sourceFeatures r opts) src n)
    (visit : Visit n path tree) (layout : LabelAudit.Layout .declaration tree idNode body) :
    r.browser = true ∧ scriptIsStrict n = false := by
  have allowed := (atLabel ok visit layout).2.1
  simpa [LabelAudit.Kind.allowed,effective,config,base] using allowed

/-- Every admitted direct label chain compiles with the expected
top-level names and flags, given translations at its final target.
The declaration case uses the Annex B gate and the actual declaration's
parameter and body obligations. -/
theorem local_of_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .LabelledStatement) (ready : Ready r opts n y s k) :
    Local r opts (config r (base r) n) y s := by
  subst k
  have known : Known s.tree := by
    unfold Known
    rw [← direct_scope req]
    exact Hoistable.direct_vars ok req
  obtain ⟨_,_,_,layout,named⟩ := shape req
  obtain ⟨sc,names,eq,left,right,part,translated,lex,vars,flags⟩ :=
    compile_chain ok ready .first ⟨req.occurrence,req.inheritance⟩ known layout named
  refine ⟨part,by rw [req.noTail];exact translated,⟨sc,(direct_scope req).trans eq,?_,?_⟩,flags⟩
  · rw [left]
    simp [StatementAudit.lexical,lex]
    rfl
  · simpa only [StatementAudit.variables,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,vars] using right

end Ecma262.Runtime.StatementAudit.Labelled
