module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Arrow

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators.Select
open Grammar Layouts Chains Residual SourceRejection SourceCode

private def meaning (op : Atom) (word : Word) :=
  marks word && word != [63] && word != arrowWord &&
    (if explicit.contains word then Atom.word word else compoundOp) == op

set_option smartUnfolding false
set_option maxRecDepth 8192

private theorem operatorText (p : Licensed c .AssignmentOperator env ts rest xs) :
    ∃ t, ts = [t] ∧ meaning compoundOp (spellingOf t) = true := by
  let good : List Atom → Bool := fun row =>
    match row with
    | [.word word] => meaning compoundOp word
    | _ => false
  have checked : (rows c .AssignmentOperator).all good = true := rfl
  obtain ⟨_,m,h⟩ := layout rfl p
  have ok := List.all_eq_true.mp checked _ m
  rw [←p.span]
  unfold good at ok
  split at ok
  · obtain ⟨t,_,rfl,e,tail⟩ := Holes.stripWord h
    cases tail
    exact ⟨t,rfl,by unfold spellingOf;rw [e];exact ok⟩
  · contradiction

private theorem operation (p : Licensed c .LeftHandSideExpression (bindArgs c env Holes.args)
    ts rest xs) (op : meaning a (spellingOf t)) (tail : Stream) :
    Result env (ts ++ t :: tail) (ordinary a,[ts.length,1,tail.length]) := by
  have ready := free p (w := env .Await) (by decide) ⟨by intros;contradiction,by intro;rfl⟩
    rfl rfl (by decide)
  have good := normal p (by decide)
  have start : Normal env ts := good
  have ne : ts ≠ [] := by
    rintro rfl
    have bad := nullable p
    contradiction
  simp only [meaning,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at op
  obtain ⟨⟨⟨yes,no⟩,other⟩,which⟩ := op
  have ok := Result.other (start.append ne _).ordinary (event ready rfl yes tail)
  unfold decode at ok
  simp only [no,other,ite_false,which,List.length_append,List.length_cons] at ok
  have offset : ts.length + (tail.length + 1) - ts.length - 1 = tail.length := by omega
  rwa [offset] at ok

private def base := [[conditional],[yieldCall],[arrow],[asyncArrow],ordinary compoundOp]
private def choices := base ++ explicit.map (fun w => ordinary (.word w))

private theorem project (p : Licensed c .AssignmentExpression env ts rest xs)
    (m : row ∈ rows c .AssignmentExpression) (h : Fits c env row xs) :
    Result env ts (row,xs.map width) := by
  have pick : row ∈ choices := by
    change row ∈ [[conditional],[yieldCall],[arrow],[asyncArrow],ordinary (.word [61]),
      ordinary compoundOp,ordinary (.word [38,38,61]),ordinary (.word [124,124,61]),
      ordinary (.word [63,63,61])] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases List.mem_append.mp pick with direct|word
  · simp only [base,List.mem_cons,List.not_mem_nil,or_false] at direct
    rcases direct with rfl|rfl|rfl|rfl|rfl
    · cases h with
      | call _ lic tail =>
        cases tail
        rw [←p.span]
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact conditionalResult lic
    · exact yieldResult p h
    · cases h with
      | call _ lic tail =>
        cases tail
        rw [←p.span]
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact arrowResult lic env
    · cases h with
      | call _ lic tail =>
        cases tail
        rw [←p.span]
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact asyncResult lic
    · cases h with
      | call _ lic more =>
        cases more with
        | call _ op last =>
          obtain ⟨t,rfl,e⟩ := operatorText op
          cases last with
          | call _ _ tail =>
            cases tail
            rw [←p.span]
            simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
            exact operation lic e _
  · obtain ⟨w,mem,rfl⟩ := List.mem_map.mp word
    have checked : explicit.all (fun v => meaning (.word v) v) = true := rfl
    unfold ordinary at h
    cases h with
    | call _ lic more =>
      obtain ⟨t,_,rfl,e,last⟩ := Holes.stripWord more
      have ok : meaning (.word w) (spellingOf t) := by
        unfold spellingOf
        rw [e]
        exact List.all_eq_true.mp checked _ mem
      cases last with
      | call _ _ tail =>
        cases tail
        rw [←p.span]
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact operation lic ok _

theorem assignmentExpression (c : Config) (n m d : Nat) :
    Safe c n m d .AssignmentExpression := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  obtain ⟨rfl,sizes⟩ := Prod.mk.inj ((project p l a).unique (project q r b))
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 sizes)


def selected : NT → Bool
  | .AssignmentExpression => true
  | _ => false

theorem selectedSound (yes : selected nt = true) : Safe c n m d nt := by
  unfold selected at yes
  split at yes
  · exact assignmentExpression _ _ _ _
  · contradiction

def active (c : Config) (n m d : Nat) :=
  (Arithmetic.active c n m d).filter fun nt => !selected nt

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (active (entry.config f) n m d) := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Arithmetic.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n m d => (bad n m d).refine _ fun _ yes => selectedSound yes⟩

end Ecma262.Runtime.SourceAgreement.Localization.Operators.Select
