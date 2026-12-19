module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Region
public import Ecma262.Runtime.StatementAudit.ClassesCore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.Fields
open Grammar SourceCode ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit (Called Request Local base config)
open StatementAudit.Classes (Route declaration_strict)
open StatementAudit.Bindings (Retained)

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node}
    {s : StatementAudit.Site} {k : NT} {ts : Stream} {ρ : Env} {xs : List Node}
    {path : List Nat} {ctx : Context} {c : Config}

def Bases (ctx : Context) (root : Node) :=
  ∀ x, Below root x → Input ctx .LeftHandSideExpression x → Typed ctx x

private theorem field_child (gen : Called c (.production .ClassElement ts ρ xs))
    (mem : z ∈ xs) (kind : z.symbol = some .FieldDefinition) : Retained c .FieldDefinition z := by
  have info := StatementAudit.Classes.called_layout gen (by decide)
  cases z with
  | terminal => contradiction
  | production =>
    cases kind
    exact retained (info.calls _ mem _ _ _ _ rfl)
  | token =>
    obtain ⟨row,m,tags⟩ := info.row
    have found := List.mem_map_of_mem (f := tag) mem
    rw [tags] at found
    change row ∈ [_,_,_,_,_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [symbol,tag] at found

theorem declaration_members (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration)
    (route : Route s.tree s.path x path) (tag : x.symbol = some .ClassElement)
    (ready : Ready (strict (script r opts n)) s.tree)
    (noMethods : s.tree.contains .MethodDefinition = false)
    (noBlocks : s.tree.contains .ClassStaticBlock = false) :
    StatementAudit.Classes.Members r opts n x path := by
  intro i z index k kind sym
  have mem := List.mem_of_getElem? index
  have loc := route.within.child mem
  simp only [StatementAudit.Classes.elementKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl
  · exact False.elim (Bool.noConfusion (noMethods.symm.trans (loc.position.contains sym)))
  · have valid := route.valid (declaration_strict ok req)
    have input : Input (strict (script r opts n)) .FieldDefinition z := by
      refine ⟨?_,valid.child mem (fun _ => rfl)⟩
      cases x with
      | terminal => contradiction
      | token => exact False.elim (route.not_token req rfl)
      | production =>
        cases tag
        exact field_child (route.called req.original rfl) mem sym
    exact member input (ready.below loc.position) (i::path)
  · exact False.elim (Bool.noConfusion (noBlocks.symm.trans (loc.position.contains sym)))

theorem declaration_base (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration)
    (route : Route s.tree s.path x path) (tag : x.symbol = some .ClassHeritage)
    (bases : Bases (strict (script r opts n)) s.tree) :
    StatementAudit.Classes.Demand r opts n x path := by
  cases x with
  | terminal => contradiction
  | token => exact False.elim (route.not_token req rfl)
  | production =>
    cases tag
    have gen := route.called req.original rfl
    have valid := route.valid (declaration_strict ok req)
    cases StatementAudit.Classes.heritage gen with | word next =>
    cases next with | call lhs last =>
    cases last
    intro expr slot _
    cases slot
    have sub : Input (strict (script r opts n)) .LeftHandSideExpression _ :=
      ⟨retained lhs,valid.child (.tail _ (.head _)) (fun _ => rfl)⟩
    exact (bases _ (route.within.child (.tail _ (.head _))) sub).expression (1::path) false

/-- The grammar and the accepted-source traversal discharge the name,
class-tail and strictness checks. All remaining expressions are strict
proper descendants: the heritage, computed names and initializers. -/
theorem ready_declaration (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (ready : Ready (strict (script r opts n)) s.tree)
    (bases : Bases (strict (script r opts n)) s.tree)
    (noMethods : s.tree.contains .MethodDefinition = false)
    (noBlocks : s.tree.contains .ClassStaticBlock = false) :
    StatementAudit.Classes.Ready r opts n y s k := by
  subst k
  apply StatementAudit.Classes.ready_of_children req rfl
  intro x path route
  split
  · rename_i tag
    exact declaration_members ok req route tag ready noMethods noBlocks
  · rename_i tag
    exact declaration_base ok req route tag bases
  · exact True.intro

theorem declaration (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (ready : Ready (strict (script r opts n)) s.tree)
    (bases : Bases (strict (script r opts n)) s.tree)
    (noMethods : s.tree.contains .MethodDefinition = false)
    (noBlocks : s.tree.contains .ClassStaticBlock = false) :
    Local r opts (config r (base r) n) y s :=
  StatementAudit.Classes.local_of_ready ok req kind
    (ready_declaration ok req kind ready bases noMethods noBlocks)

/-- The accepted-source induction includes classes in the heritage,
computed keys and initializers. Each class introduces strict mode afresh. -/
theorem local_fields (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (test : Region.clean s.tree = true) : Local r opts (config r (base r) n) y s := by
  have ih := Region.smaller (CheckedTree.of_accepted ok) ⟨_,req.occurrence⟩ test (strict (script r opts n))
  have excluded := Region.clean_iff.mp test
  exact declaration ok req kind (ready ih)
    (fun x pos p => (ih x pos).typed (by decide) (by decide) p)
    (excluded _ (by decide)) (excluded _ (by decide))

end Ecma262.Runtime.ExpressionCoverage.Classes.Fields
