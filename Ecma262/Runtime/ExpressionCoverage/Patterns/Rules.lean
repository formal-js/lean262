module

public import Ecma262.Runtime.ExpressionCoverage.Patterns.Targets

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Patterns
open Grammar ScriptSyntax SourceAgreement.Localization.Layouts
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 12288
set_option maxHeartbeats 3000000

/-- These are the rules whose compiler branch depends only on the
grammar row and the shape of the translated children. Target checks,
shorthand and rest-property constraints are discharged separately. -/
def joins := [NT.AssignmentPattern,.ObjectAssignmentPattern,.ArrayAssignmentPattern,
  .AssignmentElementList,.AssignmentPropertyList,.AssignmentElisionElement,.AssignmentElement,
  .AssignmentRestElement]

def levels := joins ++ [.Initializer,.Elision,.DestructuringAssignmentTarget,
  .AssignmentProperty,.AssignmentRestProperty]

inductive Output : NT → PatternPiece → Prop where
  | assignment : Output .AssignmentPattern (.assignment p)
  | object : Output .ObjectAssignmentPattern (.assignment p)
  | array : Output .ArrayAssignmentPattern (.assignment p)
  | entries : Output .AssignmentElementList (.entries es)
  | properties : Output .AssignmentPropertyList (.properties ps)
  | entry : Output .AssignmentElisionElement (.entries es)
  | element : Output .AssignmentElement (.element e)
  | restElement : Output .AssignmentRestElement (.rest t)
  | init : Output .Initializer (.part (.expression e))
  | gap : Output .Elision (.part (.literal (.elision n)))
  | target : Output .DestructuringAssignmentTarget (.target t)
  | property : Output .AssignmentProperty (.properties ps)
  | restProperty : Output .AssignmentRestProperty (.rest (Destructuring.expressionTarget e))

def Result (ctx : Context) (k : NT) (x : Node) (path : List Nat) :=
  ∃ part, Gives ctx path x (DestructuringAudit.piece part) ∧ Output k part

inductive Match : List Atom → List PatternPiece → Prop where
  | nil : Match [] []
  | word (tail : Match row parts) : Match (.word w :: row) (.part (.word w) :: parts)
  | call (output : Output k v) (tail : Match row parts) : Match (.call k args :: row) (v :: parts)

def allowed : Atom → Bool
  | .word _ => true
  | .call k _ => levels.contains k
  | _ => false

variable {c : Config} {k j : NT} {ctx : Context} {x : Node} {xs : List Node}
    {ts : Grammar.Stream} {ρ : Env} {row : List Atom} {parts : List PatternPiece}

theorem checked (m : k ∈ joins) : k ∈ DestructuringAudit.symbols ∧ k ≠ .DestructuringAssignmentTarget ∧
    (rows c k).all (·.all allowed) = true := by
  simp only [joins,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by decide,rfl⟩

/-- Every expanded production is checked with arbitrary child code
values and with the concrete runtime Destructuring.production. -/
theorem combine (m : k ∈ joins) (mem : row ∈ rows c k)
    (matchRow : Match row parts) (r : Realm) (cfg : Config) :
    ∃ answer, Destructuring.production cfg k parts = .ok answer ∧ Output k answer := by
  simp only [joins,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    first
    | change row ∈ [_,_] at mem
    | change row ∈ [_,_,_,_,_] at mem
    | change row ∈ [_,_,_,_,_,_,_,_,_] at mem
    | change row ∈ [_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    first
    | (rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    | (rcases mem with rfl|rfl|rfl|rfl|rfl)
    | (rcases mem with rfl|rfl)
    | subst row
  all_goals
    repeat' first
      | cases matchRow; rename_i op matchRow; guard_hyp op : Output _ _; cases op
      | cases matchRow; rename_i matchRow; guard_hyp matchRow : Match _ _
      | cases matchRow
    exact ⟨_,rfl,by constructor⟩

def Next (ctx : Context) (x : Node) :=
  ∀ y ∈ x.children, ∀ j ∈ levels, Input ctx j y → ∀ path, Result ctx j y path

private theorem collect (sh : Row ctx.grammar row xs) (ok : row.all allowed = true)
    (more : ∀ y ∈ xs, ∀ j ∈ levels, Retained ctx.grammar j y → ∀ path, Result ctx j y path)
    (path : List Nat) (i : Nat) :
    ∃ parts, Pieces ctx path i xs parts ∧ Match row parts := by
  induction sh generalizing i with
  | nil => exact ⟨_,.nil,.nil⟩
  | token => contradiction
  | word text _ ih =>
    obtain ⟨_,code,shape⟩ := ih (Bool.and_eq_true_iff.mp ok).2
      (fun y m => more y (.tail _ m)) (i+1)
    exact ⟨_,.word text code,.word shape⟩
  | call generated _ ih =>
    obtain ⟨mem,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,code,shape⟩ := ih rest (fun y m => more y (.tail _ m)) (i+1)
    obtain ⟨v,h,out⟩ := more _ (.head _) _ (List.contains_iff_mem.mp mem) generated (i::path)
    exact ⟨v::_,.cons h code,.call out shape⟩

theorem join (p : Input ctx k x) (kind : k ∈ joins) (more : Next ctx x) (path : List Nat) :
    Result ctx k x path := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨m,ordinary,all⟩ := checked (c := ctx.grammar) kind
  obtain ⟨row,mem,h⟩ := grammar p (.tail _ m) ordinary
  obtain ⟨parts,code,shape⟩ := collect h (List.all_eq_true.mp all _ mem)
    (fun y a j b g => more _ a j b (sub p (.tail _ m) a g)) path 0
  obtain ⟨v,ok,out⟩ := combine kind mem shape ctx.realm ctx.cfg
  have done := built p.valid m parts code ok
  refine ⟨v,?_,out⟩
  cases out <;> first | exact done | contradiction

end Ecma262.Runtime.ExpressionCoverage.Patterns
