module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Static
public import Ecma262.Runtime.ExpressionCoverage.Classes.Fields.Declarations

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.Methods
open Grammar SourceCode ScriptSyntax SourceAgreement.Localization Layouts
open StatementAudit (Called Request Local base config)
open StatementAudit.Classes (Route declaration_strict)
open StatementAudit.Bindings (Retained)

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node}
    {s : StatementAudit.Site} {k : NT} {ts : Stream} {ρ : Env} {xs : List Node}
    {path : List Nat} {c : Config}

/-- Every immediate non-terminal in a ClassElement is a syntactic call.
In particular no lexical token, including the static word, can supply
the MethodDefinition child at the method's site. -/
theorem called_member (gen : Called c (.production .ClassElement ts ρ xs))
    (mem : z ∈ xs) (kind : z.symbol = some k) : Retained c k z := by
  have info := StatementAudit.Classes.called_layout gen (by decide)
  cases z with
  | terminal => contradiction
  | production =>
    cases kind
    exact retained (info.calls _ mem _ _ _ _ rfl)
  | token =>
    obtain ⟨r,m,tags⟩ := info.row
    have found := List.mem_map_of_mem (f := tag) mem
    rw [tags] at found
    change r ∈ [_,_,_,_,_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [symbol,tag] at found

theorem declaration_members (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration)
    (route : Route s.tree s.path x path) (tag : x.symbol = some .ClassElement)
    (ih : Smaller (strict (script r opts n)) s.tree)
    (methods : Ready (strict (script r opts n)) s.tree)
    (blocks : Blocks (strict (script r opts n)) s.tree) :
    StatementAudit.Classes.Members r opts n x path := by
  intro i z index j kind sym
  have mem := List.mem_of_getElem? index
  have valid := route.valid (declaration_strict ok req)
  have input : Input (strict (script r opts n)) j z := by
    refine ⟨?_,valid.child mem (fun _ => rfl)⟩
    cases x with
    | terminal => contradiction
    | token => exact False.elim (route.not_token req rfl)
    | production =>
      cases tag
      exact called_member (route.called req.original rfl) mem sym
  exact local_member ih methods blocks (route.within.child mem) kind input (i::path)

theorem declaration_of_methods (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (ih : Smaller (strict (script r opts n)) s.tree)
    (methods : Ready (strict (script r opts n)) s.tree)
    (blocks : Blocks (strict (script r opts n)) s.tree) :
    Local r opts (config r (base r) n) y s := by
  subst k
  apply StatementAudit.Classes.local_of_children ok req rfl
  intro x path route
  split
  · rename_i tag
    exact declaration_members ok req route tag ih methods blocks
  · rename_i tag
    exact Fields.declaration_base ok req route tag
      (fun a loc p => (ih a loc).typed (by decide) (by decide) p)
  · exact True.intro

theorem declaration (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (ih : Smaller (strict (script r opts n)) s.tree)
    (methods : Simple s.tree) (noBlocks : s.tree.contains .ClassStaticBlock = false) :
    Local r opts (config r (base r) n) y s := by
  subst k
  have tag : s.tree.symbol = some .ClassDeclaration := by
    obtain ⟨_,_,_,shape⟩ := req.production
    rw [shape]
    rfl
  refine declaration_of_methods ok req rfl ih
    (ready ok ⟨_,req.occurrence⟩ (.inr tag) ?_ ih methods) (blocks_absent noBlocks)
  simp [script,config,base,Entry.config,sourceFeatures,Entry.goal]

end Ecma262.Runtime.ExpressionCoverage.Classes.Methods
