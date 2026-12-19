module

public import Ecma262.Runtime.ExpressionCoverage.Core
public import Ecma262.Runtime.StatementAudit.Bindings

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Bindings
open Grammar ScriptSyntax SourceCode ExpressionCoverage
open SourceAgreement.Localization.Layouts (rows)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {n x y z root : Node} {s : Site}
    {nt k j : NT} {c : Config} {ctx : Context} {xs : List Node}
    {start path : List Nat}

/-- All eight declaration wrappers use only calls and literal words.
In particular an operand on one of these paths has a licensed production,
never a token masquerading as a nonterminal of the same name. -/
private def syntactic : Atom → Bool
  | .word .. | .call .. => true
  | _ => false

private theorem row_syntactic (kind : nt ∈ symbols) (mem : row ∈ rows c nt) :
    row.all syntactic = true := by
  have table : (rows c nt).all (·.all syntactic) = true := by
    simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact List.all_eq_true.mp table _ mem

private theorem Row.generated (p : Row c row xs) (shape : row.all syntactic = true)
    (mem : z ∈ xs) (tag : z.symbol = some k) : Retained c k z := by
  induction p with
  | nil => contradiction
  | word _ _ ih =>
    cases mem with
    | head => contradiction
    | tail _ m => exact ih shape m
  | token => contradiction
  | call sub _ ih =>
    cases mem with
    | head => cases tag; exact sub
    | tail _ m => exact ih shape m

theorem Route.within (p : Route root start x path) : Within root x := by
  induction p with
  | self => exact .self _
  | child _ _ idx ih => exact (ih.child (List.mem_of_getElem? idx)).position

/-- Transfer the actual generated production and inherited strictness
to any nonterminal reached through the declaration list and initializer.
The property stops at an assignment expression or binding pattern. -/
theorem Route.input (p : Route root start x path) (source : Input ctx nt root)
    (tag : x.symbol = some k) : Input ctx k x := by
  induction p generalizing k with
  | self =>
    cases Option.some.inj (source.tag.symm.trans tag)
    exact source
  | @child _ parent _ _ _ _ z above kind index ih =>
    have before := ih (k := parent) rfl
    obtain ⟨_,m,h⟩ := projected before.generated kind
    have mem := List.mem_of_getElem? index
    refine ⟨h.generated (row_syntactic kind m) mem tag,before.valid.child mem ?_⟩
    intro rest
    simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases ctx.cfg.strict <;> cases z <;> rfl

theorem ready_within (source : Input (ExpressionCoverage.script r opts n) k s.tree)
    (whereIs : Within root s.tree) (covered : core root = true)
    (clean : root.contains .BindingPattern = false) : Ready r opts n y s k := by
  intro x path route
  have here := whereIs.trans route.within
  unfold Demand
  split
  · rename_i tag
    exact (core_typed covered here (by decide) (by decide) (route.input source tag)).expression path false
  · rename_i tag
    exact False.elim (Bool.false_ne_true (clean.symm.trans (here.contains tag)))
  · exact True.intro

theorem declarationInput (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) :
    Input (ExpressionCoverage.script r opts n) k s.tree := by
  refine ⟨?_,valid_script ok req.occurrence req.inheritance⟩
  obtain ⟨_,_,_,leaf⟩ := req.production
  have h := req.original
  rw [leaf] at h ⊢
  exact retained h

/-- Direct script declarations may have initializers of arbitrary
depth in the supported expression grammar. No separate translation
hypothesis is required for any of these initializers. -/
theorem ready_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .VariableStatement ∨ k = .LexicalDeclaration)
    (covered : core n = true) (clean : n.contains .BindingPattern = false) :
    Ready r opts n y s k := by
  rcases kind with rfl|rfl <;>
    exact ready_within (declarationInput ok req) ⟨_,req.occurrence⟩ covered clean

theorem local_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .VariableStatement ∨ k = .LexicalDeclaration)
    (covered : core n = true) (clean : n.contains .BindingPattern = false) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_core ok req kind covered clean)

end Ecma262.Runtime.StatementAudit.Bindings
