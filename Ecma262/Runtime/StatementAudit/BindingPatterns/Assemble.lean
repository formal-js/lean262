module

public import Ecma262.Runtime.StatementAudit.BindingPatterns.Productions
public import Ecma262.Runtime.StatementAudit.BindingPatterns.Leaves

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.BindingPatterns
open Grammar ExpressionCoverage
open Bindings (Retained Row)
open SourceAgreement.Localization.Layouts (rows)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {c : Config} {ctx : Context} {k : NT} {x top : Node} {xs : List Node}
    {row : List Atom} {part : PatternPiece}

private theorem handled (m : k ∈ kinds) :
    k ∈ DestructuringAudit.symbols ∧ k ≠ .DestructuringAssignmentTarget := by
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Output.piece (out : Output k x part) (m : k ∈ kinds) :
    DestructuringAudit.piece part = .pattern part := by
  cases out <;> first | rfl | contradiction

private def allowed : Atom → Bool
  | .call j _ => childKinds.contains j
  | .word _ => true
  | _ => false

private theorem table (kind : k ∈ kinds) (mem : row ∈ rows c k) :
    row.all allowed = true := by
  have all : (rows c k).all (·.all allowed) = true := by
    simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact List.all_eq_true.mp all _ mem

private theorem kids (h : Row ctx.grammar row xs) (shape : row.all allowed = true)
    (ih : ∀ y ∈ xs, ∀ j ∈ childKinds, Retained ctx.grammar j y → ∀ path, Compiled ctx j y path)
    (path : List Nat) (i : Nat) :
    ∃ ps, Patterns.Pieces ctx path i xs ps ∧ Values row xs ps := by
  induction h generalizing i with
  | nil => exact ⟨_,.nil,.nil⟩
  | word spelling _ rec =>
    obtain ⟨_,tail,v⟩ := rec shape (fun y m => ih y (.tail _ m)) (i+1)
    exact ⟨_,.word spelling tail,.word v⟩
  | token => contradiction
  | call sub _ rec =>
    obtain ⟨head,more⟩ := Bool.and_eq_true_iff.mp shape
    obtain ⟨_,compile,out⟩ := ih _ (.head _) _ (List.contains_iff_mem.mp head) sub (i::path)
    obtain ⟨_,tail,v⟩ := rec more (fun y m => ih y (.tail _ m)) (i+1)
    exact ⟨_,.cons compile tail,.call out v⟩

/-- Follow only actual child positions. Both the recursively compiled
piece and its name list come from the same retained child at that index. -/
theorem build {x : Node} {k : NT} (p : Input ctx k x) (m : k ∈ childKinds) (pos : Within top x)
    (ready : Ready ctx top) (path : List Nat) : Compiled ctx k x path := by
  rcases List.mem_append.mp m with inner|leaf
  · obtain ⟨ts,ρ,xs,node⟩ := p.shape
    rw [node] at p pos ⊢
    obtain ⟨pat,ordinary⟩ := handled inner
    obtain ⟨_,mem,h⟩ := Patterns.grammar p (.tail _ pat) ordinary
    have each : ∀ y ∈ xs, ∀ j ∈ childKinds, Retained ctx.grammar j y → ∀ q, Compiled ctx j y q := by
      intro y child j innerChild gen q
      exact build (Patterns.sub p (.tail _ pat) child gen) innerChild (pos.child child).position ready q
    obtain ⟨parts,done,values⟩ := kids h (table inner mem) each path 0
    obtain ⟨answer,ok,out⟩ := result (ctx := ctx) (ts := ts) (ρ := ρ) inner mem values
    refine ⟨answer,?_,out⟩
    rw [out.piece inner]
    exact Patterns.built p.valid pat parts done ok
  · exact leaves p leaf pos ready path
termination_by sizeOf x
decreasing_by
  have smaller := List.sizeOf_lt_of_mem child
  rw [node]
  simp
  omega

theorem patternWithin (p : Input ctx .BindingPattern x) (pos : Within top x)
    (ready : Ready ctx top) (path : List Nat) :
    ∃ b, boundNames x = .ok b.names ∧ Patterns.Gives ctx path x (.pattern (.binding b)) := by
  obtain ⟨_,done,out⟩ := build p (by decide) pos ready path
  cases out with
  | binding names => exact ⟨_,names,done⟩

theorem pattern (p : Input ctx .BindingPattern x) (ready : Ready ctx x) (path : List Nat) :
    ∃ b, boundNames x = .ok b.names ∧ Patterns.Gives ctx path x (.pattern (.binding b)) :=
  patternWithin p (.self _) ready path

end Ecma262.Runtime.StatementAudit.BindingPatterns
