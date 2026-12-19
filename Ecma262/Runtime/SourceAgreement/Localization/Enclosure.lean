module

public import Ecma262.Runtime.SourceAgreement.Localization.CommaEdges

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Enclosure
open Grammar LexicalAudit Layouts Nesting

def Nonnegative (ts : Stream) :=
  ∀ left t right, ts = left ++ t :: right → 0 ≤ depth left

private theorem ceiling (t : Token) : (stamp t).2 ≤ 14 := by
  unfold stamp physical
  split
  · exact Int.le_refl _
  · split
    · exact Int.le_refl _
    split
    · exact Int.le_refl _
    split
    · exact Int.le_refl _
    unfold plain
    split <;> decide

set_option maxRecDepth 8192 in
private theorem floor (nt : NT) : 0 ≤ threshold nt := by
  unfold threshold
  split <;> decide

/-- Before consuming any token inside a constituent its depth is
nonnegative, including in TemplateSpans where the final depth is -1. -/
theorem nonnegative (syn : syntactic nt = true) (h : Licensed c nt env ts rest xs) :
    Nonnegative ts := by
  intro left t right eq
  have ok := (summary h syn).lower _ _ _ eq
  have limit := ceiling t
  have low := floor nt
  omega

theorem Nonnegative.append (p : Nonnegative xs) (q : Nonnegative ys)
    (zero : depth xs = 0) : Nonnegative (xs ++ ys) := by
  intro left t right eq
  rcases List.append_eq_append_iff.mp eq with ⟨more,rfl,h⟩|⟨more,rfl,h⟩
  · rw [add,zero,Int.zero_add]
    exact q more t right h
  · cases more with
    | nil => rw [List.append_nil] at zero;omega
    | cons _ tail =>
      cases h
      exact p _ _ _ rfl

private theorem one (t : Token) : Nonnegative [t] := by
  intro left u right eq
  cases left with
  | nil => exact Int.le_refl _
  | cons _ _ => simp at eq

/-- An enclosing pair can have any number of balanced children.
Commas or other punctuation between children do not affect the depth. -/
def interior : List Atom → Bool
  | [.word w] => (physical w).1 == -1
  | .word w :: tail => (physical w).1 == 0 && interior tail
  | .call nt _ :: tail => delta nt == 0 && interior tail
  | _ => false

private theorem inside (h : Fits c env slots xs) (ok : interior slots = true) :
    Nonnegative (xs.flatMap Node.span) := by
  induction h with
  | done | token => contradiction
  | @word body _ t p ih =>
    cases body with
    | nil =>
      cases p
      exact one t
    | cons x body =>
      have k : (physical (t.text.map Fin.val)).1 == 0 && interior (x :: body) :=
        ok
      have change : (stamp t).1 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp k).1
      exact (one t).append (ih (Bool.and_eq_true_iff.mp k).2)
        (by rw [cons,change];rfl)
  | call syn lic _ ih =>
    obtain ⟨no,k⟩ := Bool.and_eq_true_iff.mp ok
    exact (nonnegative syn lic).append (ih k)
      ((summary lic syn).balance.trans (beq_iff_eq.mp no))

structure Whole (ts : Stream) : Prop where
  present : ts ≠ []
  proper : ∀ a b, ts = a ++ b → a ≠ [] → depth a = 0 → b = []

private theorem singleton (t : Token) : Whole [t] := by
  refine ⟨List.cons_ne_nil _ _,?_⟩
  rintro (_|⟨_,tail⟩) b eq ne _
  · contradiction
  · exact (List.append_eq_nil_iff.mp (List.cons.inj eq).2.symm).2

theorem pair (first : (stamp t).1 = 1) (inside : Nonnegative ts) : Whole (t :: ts) := by
  refine ⟨List.cons_ne_nil _ _,?_⟩
  rintro (_|⟨_,pre⟩) (_|⟨u,ys⟩) eq ne zero <;> try contradiction
  · rfl
  obtain ⟨rfl,same⟩ := List.cons.inj eq
  have pos := inside pre u ys same
  rw [cons,first] at zero
  omega


private def classify (child : NT → Bool) : List Atom → Bool
  | [.word _] | [.token ..] => true
  | [.call nt _] => child nt
  | .word w :: tail => (physical w).1 == 1 && interior tail
  | _ => false

def isolated (c : Config) : Nat → List Atom → Bool
  | 0 => classify fun _ => false
  | n+1 => classify fun nt => (rows c nt).all (isolated c n)

private theorem project {child : NT → Bool} (h : Fits c env slots xs)
    (ok : classify child slots = true)
    (branch : ∀ {nt env ts rest xs}, syntactic nt = true →
      Licensed c nt env ts rest xs → child nt = true → Whole ts) :
    Whole (xs.flatMap Node.span) := by
  cases h with
  | done => contradiction
  | @word body _ t more =>
    cases body with
    | nil => cases more;exact singleton t
    | cons a tail =>
      obtain ⟨head,insideOk⟩ := Bool.and_eq_true_iff.mp ok
      exact pair (beq_iff_eq.mp head) (inside more insideOk)
  | @token body _ _ _ t _ more =>
    cases body with
    | nil => cases more;exact singleton _
    | cons => contradiction
  | @call nt _ _ _ _ body _ syn lic more =>
    cases body with
    | nil =>
      cases more
      simpa only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] using
        branch syn lic ok
    | cons => contradiction

theorem whole (h : Fits c env slots xs) (ok : isolated c n slots = true) :
    Whole (xs.flatMap Node.span) := by
  induction n generalizing env slots xs with
  | zero => exact project h ok (child := fun _ => false) (by intros;contradiction)
  | succ n ih =>
    rw [isolated] at ok
    apply project h ok
    intro nt env ts rest children syn lic yes
    obtain ⟨_,m,p⟩ := layout syn lic
    have k := ih p (List.all_eq_true.mp yes _ m)
    rwa [lic.span] at k

theorem intact (h : Licensed c nt env ts rest xs) (syn : syntactic nt = true)
    (ok : (rows c nt).all (isolated c n) = true) : Whole ts := by
  obtain ⟨_,m,p⟩ := layout syn h
  have k := whole p (List.all_eq_true.mp ok _ m)
  rwa [h.span] at k

theorem Whole.unique (p : Whole xs) (q : Whole ys)
    (a : depth xs = 0) (b : depth ys = 0)
    (eq : xs ++ rest = ys ++ tail) : xs = ys := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,k,_⟩|⟨extra,k,_⟩
  · rw [q.proper _ _ k p.present a,List.append_nil] at k;exact k.symm
  · rw [p.proper _ _ k q.present b,List.append_nil] at k;exact k

end Ecma262.Runtime.SourceAgreement.Localization.Enclosure
