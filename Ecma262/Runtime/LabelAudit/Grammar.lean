module

public import Ecma262.Runtime.LabelAudit.Scope

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LabelAudit
open Grammar Grammar.ASI

inductive Kind where
  | statement | declaration
  deriving DecidableEq

def Kind.goal : Kind → NT
  | .statement => .Statement
  | .declaration => .FunctionDeclaration

def Kind.allowed (cfg : Config) : Kind → Bool
  | .statement => true
  | .declaration => cfg.annexB && !(cfg.strict || cfg.moduleGoal)

/-- The child to be evaluated is the sole production under
LabelledItem. Keep it distinct from both the identifier and the item. -/
inductive Layout (kind : Kind) : Node → Node → Node → Prop
  | mk (colon : spelling delimiter = [58]) :
    Layout kind (.production .LabelledStatement ts env
      [.production .LabelIdentifier name ρ names,.terminal delimiter,
       .production .LabelledItem items σ [.production kind.goal body τ xs]])
      (.production .LabelIdentifier name ρ names) (.production kind.goal body τ xs)

variable {k : Kind} {tree idNode body : Node}

theorem Layout.positions (layout : Layout k tree idNode body) :
    tree.children[0]? = some idNode ∧ idNode.symbol = some .LabelIdentifier ∧
    (tree.children[2]?).bind (fun item => item.children[0]?) = some body ∧
    body.symbol = some k.goal := by
  cases layout
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem itemShape (rule : r ∈ rulesLabelledItem)
    (p : Derivation c (productions c) ρ r.rhs ts tail) :
    ∃ (k : Kind), ∃ st σ ns, p.forest = [.production k.goal st σ ns] := by
  simp only [rulesLabelledItem,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases p with
    | call _ _ _ _ done => cases done; exact ⟨.statement,_,_,_,rfl⟩
  · cases p with
    | call _ _ _ _ done => cases done; exact ⟨.declaration,_,_,_,rfl⟩

theorem generated (d : Parse c .LabelledStatement args ts) :
    ∃ k name child, Layout k (root d) name child := by
  cases d with
  | call rule _ sub _ more =>
    cases more
    change ∃ k name child, Layout k (.production .LabelledStatement _ _ sub.forest) name child
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesLabelledStatement at rule
    simp only [rulesLabelledStatement,List.mem_singleton] at rule
    cases rule
    cases sub with
    | call _ _ _ _ delim =>
      cases delim with
      | word colon rest =>
        cases rest with
        | call itemRule _ item _ done =>
          cases done
          simp only [Derivation.forest]
          obtain ⟨k,_,_,_,shape⟩ := itemShape itemRule item
          rw [shape]
          exact ⟨k,_,_,.mk (by simp [spelling,colon])⟩

private theorem children (proof : Refines c (.production nt ts ρ xs) y)
    (choice : nt = .LabelledStatement ∨ nt = .LabelledItem) :
    ∃ ys, y = .production nt ts ρ ys ∧ RefinesChildren c xs ys := by
  rcases choice with rfl|rfl
  all_goals
    cases proof with
    | unchanged => exact ⟨_,rfl,(Ecma262.Grammar.RefinesChildren.refl _) _⟩
    | production sub => exact ⟨_,rfl,sub⟩
    | assignment _ _ whereUsed => simp [Supplemental.assignmentContext] at whereUsed

theorem Layout.refine (layout : Layout k tree idNode body) (step : Refines c tree y)
    (mask : List Bool) : ∃ x z, Layout k (restoreSpans mask y) x z := by
  cases layout with
  | mk colon =>
    obtain ⟨_,rfl,steps⟩ := children step (.inl rfl)
    cases steps with
    | cons label steps =>
      obtain ⟨_,rfl⟩ := Ecma262.Grammar.Refines.production_inv label
      cases steps with
      | cons word steps =>
        cases word
        cases steps with
        | cons item done =>
          cases done
          obtain ⟨_,rfl,kids⟩ := children item (.inr rfl)
          cases kids with
          | cons only done =>
            cases done
            obtain ⟨_,rfl⟩ := Ecma262.Grammar.Refines.production_inv only
            exact ⟨_,_,.mk colon⟩

theorem fromText (parsed : RefinedText c .LabelledStatement args text tree) :
    ∃ k name child, Layout k tree name child := by
  cases parsed with
  | parsed _ parse _ ref =>
    obtain ⟨k,_,_,layout⟩ := generated parse
    exact ⟨k,layout.refine ref.refines _⟩

open Labels

/-- Every successful label check pushes the decoded spelling for its
item. At a function declaration the outer check stops at LabelledItem.
The declaration's own FunctionBody is checked at a new boundary. -/
theorem Layout.enter (layout : Layout k tree idNode body) (s : Scope)
    (decoded : identifierStringValue idNode = some name)
    (valid : validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal idNode = true)
    (fresh : name ∉ s.active)
    (q : Check) (relevant : q ∈ [Check.duplicates,.breaks,.continues,.nesting,.syntax cfg]) :
    route q s tree = .next (s.enter name) := by
  cases layout
  simp only [List.mem_cons,List.not_mem_nil,or_false] at relevant
  rcases relevant with rfl|rfl|rfl|rfl|rfl <;>
    simp [route,Node.symbol,Node.children,badLabel,decoded,valid,fresh]

theorem Layout.item (layout : Layout k tree idNode body) (s : Scope) (cfg : Config)
    (item : tree.children[2]? = some rhs) :
    route (.syntax cfg) s rhs =
      match k with
      | .statement => .next s
      | .declaration => .stop (!k.allowed cfg) := by
  cases layout
  cases item
  cases k
  · rfl
  · cases a : cfg.annexB <;> cases b : cfg.strict <;> cases c : cfg.moduleGoal <;>
      simp [route,Node.symbol,Node.children,Kind.goal,Kind.allowed,a,b,c]

end Ecma262.Runtime.LabelAudit
