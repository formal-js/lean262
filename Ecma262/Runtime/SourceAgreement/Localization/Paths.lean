module

public import Ecma262.Runtime.SourceAgreement.Localization.Window

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Paths
open Grammar Layouts Nesting Residual SourceRejection SourceCode

private theorem choose (h : clash c n m i j all = false) (l : x ∈ all) (r : y ∈ all)
    (a : Fits c env x xs) (ax : Supplied c xs rest)
    (b : Fits c env y ys) (by' : Supplied c ys rest)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : x = y := by
  induction all with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨none,k⟩ := Bool.or_eq_false_iff.mp h
    have bad := List.any_eq_false.mp none
    rcases List.mem_cons.mp l with rfl|u <;> rcases List.mem_cons.mp r with rfl|v
    · rfl
    · exact (bad _ v (Bool.and_eq_true_iff.mpr ⟨Ecma262.Runtime.SourceAgreement.Localization.Residual.overlapping a ax b by' eq n m,crossing a ax b by' eq i j⟩)).elim
    · exact (bad _ u (Bool.and_eq_true_iff.mpr ⟨Ecma262.Runtime.SourceAgreement.Localization.Residual.overlapping b by' a ax eq.symm n m,crossing b by' a ax eq.symm i j⟩)).elim
    · exact ih k u v


private theorem sound (syn : LexicalAudit.syntactic nt)
    (no : clash c s t i j (rows c nt) = false)
    (widths : (rows c nt).all (Enclosure.determined c f) = true) : Safe c n m d nt := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,x,l,y,r,a,b,bad⟩ := bad
  have eq := p.span.trans q.span.symm
  have k := choose no l r a (p.children syn) b (q.children syn) eq
  subst y
  exact bad.elim (fun h => h.1 rfl)
    (fun h => h.2.2 (Enclosure.widths a b (List.all_eq_true.mp widths _ l) eq))

set_option smartUnfolding false

set_option maxRecDepth 18000 in
set_option maxHeartbeats 500000 in
theorem assignmentProperty (c : Config) (n m d : Nat) : Safe c n m d .AssignmentProperty :=
  sound (s := 0) (t := 0) (f := 1) (i := 4) (j := 2) rfl rfl rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 500000 in
theorem primaryExpression (c : Config) (n m d : Nat) : Safe c n m d .PrimaryExpression :=
  sound (s := 0) (t := 2) (f := 0) (i := 4) (j := 2) rfl rfl rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 500000 in
theorem bindingProperty (c : Config) (n m d : Nat) : Safe c n m d .BindingProperty :=
  sound (s := 0) (t := 0) (f := 1) (i := 5) (j := 2) rfl rfl rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 500000 in
theorem methodDefinition (c : Config) (n m d : Nat) : Safe c n m d .MethodDefinition :=
  sound (s := 0) (t := 0) (f := 2) (i := 6) (j := 2) rfl rfl rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 500000 in
theorem classElement (c : Config) (n m d : Nat) : Safe c n m d .ClassElement :=
  sound (s := 2) (t := 0) (f := 0) (i := 7) (j := 2) rfl rfl rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 500000 in
theorem importClause (c : Config) (n m d : Nat) : Safe c n m d .ImportClause :=
  sound (s := 0) (t := 0) (f := 3) (i := 7) (j := 3) rfl rfl rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 500000 in
theorem propertyDefinition (c : Config) (n m d : Nat) : Safe c n m d .PropertyDefinition :=
  sound (s := 0) (t := 0) (f := 1) (i := 7) (j := 2) rfl rfl rfl


def selected : NT → Bool
  | .ClassTail | .AsyncArrowFunction | .AssignmentProperty | .PrimaryExpression | .BindingProperty | .MethodDefinition | .ClassElement | .ImportClause | .PropertyDefinition => true
  | _ => false

theorem selectedSound (yes : selected nt = true) : Safe c n m d nt := by
  unfold selected at yes
  split at yes
  · exact classTail _ _ _ _
  · exact asyncArrow _ _ _ _
  · exact assignmentProperty _ _ _ _
  · exact primaryExpression _ _ _ _
  · exact bindingProperty _ _ _ _
  · exact methodDefinition _ _ _ _
  · exact classElement _ _ _ _
  · exact importClause _ _ _ _
  · exact propertyDefinition _ _ _ _
  · contradiction

def active (c : Config) (n m d : Nat) :=
  (Counter.active c n m d).filter fun nt => !selected nt

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (active (entry.config f) n m d) := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Counter.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n m d => (bad n m d).refine _ fun _ yes => selectedSound yes⟩

end Ecma262.Runtime.SourceAgreement.Localization.Paths
