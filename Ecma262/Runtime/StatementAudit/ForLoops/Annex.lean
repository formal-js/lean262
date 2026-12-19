module

public import Ecma262.Runtime.StatementAudit.ForLoops.Enumerate

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar SourceCode ScriptSyntax LoopAudit
open ForOfAudit (Mode Lhs)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {c cfg : Config} {ts us : Grammar.Stream}
  {ρ σ : Env} {xs ys : List Node} {k nt : NT} {x y n : Node} {s : Site}
  {path : List Nat} {ps : List Piece} {p : Piece} {ss : List Slot} {legacy : Bool}

open Declarations
open ForOfAudit (annexParts compile_annex)

def annexTree (ts : Stream) (ρ : Env) (f lp v : Stream) (id init : Node)
    (op : Stream) (expr : Node) (rp : Stream) (stmt : Node) :=
  Node.production .ForInOfStatement ts ρ [.terminal f,.terminal lp,.terminal v,id,init,
    .terminal op,expr,.terminal rp,stmt]

theorem annexPieces (h : Items r opts cfg true ForOfAudit.initialized xs ps) :
    ∃ f lp v t e ns u a zs op b d ws rp c g ys name init rhs part,
      xs = [.terminal f,.terminal lp,.terminal v,.production .BindingIdentifier t e ns,
        .production .Initializer u a zs,.terminal op,.production .Expression b d ws,
        .terminal rp,.production .Statement c g ys] ∧
      ps = annexParts name init rhs part ∧
      boundNames (.production .BindingIdentifier t e ns) = .ok [name] ∧
      varDeclaredNames (.production .Statement c g ys) =
        .ok ((blockVars part).flatMap IR.VarDecl.names) := by
  obtain ⟨_,_,_,rfl,rfl,_,lp⟩ := Items.word h
  obtain ⟨_,_,_,rfl,rfl,_,v⟩ := lp.word
  obtain ⟨_,_,_,rfl,rfl,_,id⟩ := v.word
  cases id with
  | cons item more =>
    cases item with
    | id bound =>
      cases more with
      | cons init next =>
        cases init
        obtain ⟨_,_,_,rfl,rfl,_,rhs⟩ := next.word
        obtain ⟨_,_,_,_,_,_,rfl,rfl,rp⟩ := rhs.expr
        obtain ⟨_,_,_,rfl,rfl,_,stmt⟩ := rp.word
        obtain ⟨_,_,_,_,rfl,rfl,body⟩ := stmt.body
        exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,bound,body⟩

theorem annexScope {f lp v t u op b rp : Stream} {e a d : Env} {ns zs ws : List Node}
    (sc : scopes (.production .Statement us σ ys) = .ok st) :
    namesOnly (annexTree ts ρ f lp v (.production .BindingIdentifier t e ns)
        (.production .Initializer u a zs) op (.production .Expression b d ws) rp
        (.production .Statement us σ ys))
      ([.production .BindingIdentifier t e ns] ++ st.normal.variables) := by
  unfold namesOnly
  change (do return (Scopes.same {variables := [_]}).append (← (do
    return Scopes.same {variables := (← scopes _).normal.variables})) : Declarations.Result) = _
  rw [sc];rfl

/-- Annex B is guarded by the actual local check, so a module or a
use-strict script cannot take this branch even if the raw grammar
allowed the initialized for-in production. -/
theorem initializedLoop (shape : xs.map position = ForOfAudit.initialized.map some)
    (checked : Checked r opts cfg (.production .ForInOfStatement ts ρ xs))
    (ready : Each r opts cfg (isAnnex xs) xs path 0) :
    Supported r opts cfg (.production .ForInOfStatement ts ρ xs) path := by
  have legacy : isAnnex xs = true := annex shape
  rw [legacy] at ready
  obtain ⟨_,pieces,items⟩ := compiled (.inr rfl) shape ready
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,name,init,rhs,part,rfl,rfl,id,body⟩ :=
    annexPieces items
  obtain ⟨sc,done,names⟩ := fromBody body
  have enabled := checked.annex rfl rfl
  refine ⟨initializedForIn name init rhs part,?_,⟨_,annexScope done,?_⟩,rfl,rfl,rfl,rfl⟩
  · rw [compile_annex checked.expr checked.valid pieces,enabled];rfl
  · exact names_append (one id) names

theorem supportEnumeration (origin : Origin c (.production .ForInOfStatement ts ρ xs))
    (checked : Checked r opts cfg (.production .ForInOfStatement ts ρ xs))
    (ready : Each r opts cfg (isAnnex xs) xs path 0) :
    Supported r opts cfg (.production .ForInOfStatement ts ρ xs) path := by
  rcases enumerationShape origin with ⟨_,_,shape⟩|⟨_,_,shape⟩
  · exact standard shape checked ready
  · exact initializedLoop shape checked ready

end Ecma262.Runtime.StatementAudit.ForLoops
