module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Contract

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators
open Grammar Categories Nesting Layouts Chains

def last (w : Bool) (k : Nat) (ts : Stream) := (scan w initial ts).last k

def Operand (w : Bool) (ts : Stream) :=
  (scan w initial ts).level = 0 ∧ (scan w initial ts).mode = .complete

def Tail (w : Bool) (k : Nat) (ts : Stream) :=
  ∀ s : Cursor, s.level = 0 → s.mode = .need → Holds k s (scan w s ts) .complete

def Operator (w : Bool) (rank : Nat) (t : Token) :=
  (stamp t).1 = 0 ∧ action w .complete (identify (spellingOf t)) = (.need,rank)

theorem left (p : Licensed c nt env ts rest xs) (m : nt ∈ audience)
    (ctx : Aligned w nt env) (entry : starts nt .need) (done : endMode nt = .complete) :
    Operand w ts := by
  refine ⟨?_,(contract p m ctx initial rfl entry).finalMode.trans done⟩
  rw [level,(summary p (active m).1).balance,(active m).2]
  rfl

theorem right (p : Licensed c nt env ts rest xs) (m : nt ∈ audience)
    (ctx : Aligned w nt env) (entry : starts nt .need) (done : endMode nt = .complete) :
    Tail w (levelOf nt) ts := by
  intro s h e
  rw [←done]
  exact contract p m ctx s h (by rw [e];exact entry)

theorem Tail.absent (h : Tail w k ts) : last w k ts = none :=
  (h initial rfl rfl).stable k (Nat.le_refl _)

theorem found (x : Operand w xs) (op : Operator w k t) (y : Tail w (k+1) ys) :
    last w (k+1) (xs ++ t :: ys) = some xs.length := by
  unfold last
  rw [append,next]
  have level0 : (advance w (scan w initial xs) t).level = 0 := by
    simp [advance,x.1,op.1]
  have expected : (advance w (scan w initial xs) t).mode = .need := by
    simp [advance,x.1,x.2,op.2]
  rw [(y _ level0 expected).stable _ (Nat.le_refl _)]
  simp [advance,x.1,x.2,op.2,length,show initial.pos = 0 from rfl]

private def bare : List Atom → Bool
  | [.token nt _] => !(possibilities nt).contains .privateName
  | [.word word] => kind word != .privateName
  | [.call nt _] => audience.contains nt
  | row => 1 < minimum row

set_option smartUnfolding false in
set_option maxRecDepth 8192 in
private theorem singleton (c : Config) :
    audience.all (fun nt => (rows c nt).all bare) := by rfl

theorem noPrivate (p : Licensed c nt env ts rest xs) (m : nt ∈ audience) (eq : ts = [t]) :
    kind (spellingOf t) ≠ .privateName := by
  have syn := (active m).1
  obtain ⟨row,mem,h⟩ := layout syn p
  have test := List.all_eq_true.mp (List.all_eq_true.mp (singleton c) _ m) _ mem
  have size := h.lower
  rw [p.span,eq] at size
  have words := p.span.trans eq
  unfold bare at test
  split at test
  · cases h with
    | token more =>
      cases more
      cases (p.children syn).head with
      | token cat parsed =>
        cases words
        have home := Categories.member cat parsed
        intro bad
        rw [←bad] at test
        exact Bool.noConfusion (((Bool.not_eq_true' _).mp test).symm.trans
          (List.contains_iff_mem.mpr home))
  · cases h with
    | word _ more =>
      cases more
      cases words
      exact bne_iff_ne.mp test
  · cases h with
    | call _ lic more =>
      cases more
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at words
      exact noPrivate lic (List.contains_iff_mem.mp test) words
  · exact (Nat.not_lt_of_ge size (of_decide_eq_true test)).elim
termination_by sizeOf xs
decreasing_by subst_vars;simp;omega

end Ecma262.Runtime.SourceAgreement.Localization.Operators
