module

public import Ecma262.Runtime.ModuleCoverage.Blocks
public import Ecma262.Runtime.StatementAudit.ExceptionsCore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Try
open Grammar ASI SourceCode ScriptSyntax
open ExpressionCoverage (Within)
open StatementAudit (Origin Focus Direct)
open StatementAudit.Exceptions (simpleTree wrappers Route Block)
open StatementAudit.Blocks (Normal Part Closed lex result legacy)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {c : Config}
    {n x y z : Node} {s : StatementAudit.Site} {k nt : NT}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node} {path pos : List Nat}

structure Site (r : Realm) (n x : Node) : Prop where
  loc : Within n x
  original : Origin (ModuleBody.cfg r) x
  pass : simpleTree x = true

/-- The source address includes the module item wrappers whereas the
compiler path starts at the item index. Neither path is used for the
other, including in catch binding defaults or computed keys. -/
theorem Site.child {i : Nat} (site : Site r n (.production k ts ρ xs))
    (kind : k ∈ wrappers) (index : xs[i]? = some (.production nt us σ ys)) :
    Site r n (.production nt us σ ys) := by
  have route : Route (.production k ts ρ xs) [] (.production nt us σ ys) [i] :=
    .child .self kind index
  exact ⟨(site.loc.child (List.mem_of_getElem? index)).position,
    route.origin site.original rfl,route.simple site.pass⟩

private theorem at_leaf (d : Direct x path y pos)
    (p : Focus c .StatementListItem y pos false s) : Within x s.tree := by
  have direct : Within x y := by
    clear p
    induction d with
    | first => exact (ExpressionCoverage.child (.head _)).position
    | prior _ ih => exact (ExpressionCoverage.child (.head _)).position.trans ih
    | last => exact (ExpressionCoverage.child (.tail _ (.head _))).position
  apply direct.trans
  clear d direct
  generalize eq : NT.StatementListItem = k at p
  generalize tail : false = flag at p
  clear eq tail
  induction p with
  | leaf => exact .self _
  | next _ _ _ ih => exact (ExpressionCoverage.child (.head _)).position.trans ih

theorem arm (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (site : Site r n (.production .Block ts ρ xs))
    (path : List Nat) :
    Block r opts (ModuleBody.cfg r) (.production .Block ts ρ xs) path := by
  have test : StatementAudit.Blocks.simpleTree (.production .Block ts ρ xs) = true := site.pass
  cases Ecma262.Runtime.StatementAudit.Exceptions.arm_form site.original with
  | empty => exact ⟨_,_,Blocks.empty ok site.loc,rfl,rfl,rfl,rfl⟩
  | @body list _ _ a b items =>
    have each : StatementAudit.Blocks.Each r opts (ModuleBody.cfg r) (ModuleBody.cfg r)
        list (1::path) := by
      intro z index sub d p
      have location := (site.loc.child (.tail _ (.head _))).position.trans (at_leaf d p)
      have below : Operands.Supply r opts sub.tree := fun _ atA => supply _ (location.trans atA)
      have original := p.evidence (d.generated items)
      have pass := StatementAudit.Blocks.checkedItem test d p
      obtain ⟨_,_,_,k,mem,sym⟩ := p.location
      rcases StatementAudit.Blocks.simple_kind pass sym mem with rfl|ordinary
      · obtain ⟨_,_,_,_,_,ps,eq,names,closed,run⟩ :=
          Blocks.compileBlock ok location original sym below pass sub.path
        refine ⟨result (legacy r (ModuleBody.cfg r)) ps,?_,?_,closed.flags.1,closed.flags.2⟩
        · rw [p.not_tail rfl]; exact run
        cases p.immediatePath (by decide) eq
        exact StatementAudit.Blocks.innerNames names
      · exact Blocks.ordinaryPart ok location below p original sym ordinary
    obtain ⟨_,ord⟩ := StatementAudit.order items (1::path) false
    obtain ⟨ps,done,normal,closed⟩ := StatementAudit.Blocks.assemble ord each
    have names : Normal (.production .Block ts ρ [.terminal a,list,.terminal b]) ps := normal.enclose ord
    refine ⟨_,_,Blocks.body ok site.loc names done,?_,?_,closed.flags.1,closed.flags.2⟩
    · obtain ⟨_,eq,lex,_⟩ := names
      unfold lexicallyDeclaredNames
      rw [eq]
      exact lex
    · obtain ⟨_,eq,_,vars⟩ := names
      unfold varDeclaredNames
      rw [eq]
      exact vars

end Ecma262.Runtime.ModuleCoverage.Try
