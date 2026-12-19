module

public import Ecma262.Runtime.SourceAgreement.Localization.Children

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization
open Grammar ASI Supplemental

/-- A contiguous interval of the augmented tokens. -/
def Interval (whole part : Stream) := ∃ left right : Stream, whole = left ++ part ++ right

theorem Interval.trans (a : Interval xs ys) (b : Interval ys zs) : Interval xs zs := by
  obtain ⟨l,r,rfl⟩ := a
  obtain ⟨i,j,rfl⟩ := b
  exact ⟨l ++ i,j ++ r,by simp⟩

theorem interval_child (h : Spanned (.production nt ts env xs)) (mem : x ∈ xs) :
    Spanned x ∧ Interval ts x.span := by
  cases h with
  | production span below =>
    refine ⟨below x mem,?_⟩
    obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
    refine ⟨left.flatMap Node.span,right.flatMap Node.span,?_⟩
    simp [←span]

def UniqueGoal (c : Config) (goal : NT) (args : List Argument) (ts : Stream) :=
  ∀ p q : Parse c goal args ts, root p = root q

def UniqueSupplements (c : Config) (ts : Stream) :=
  ∀ {span}, Interval ts span → ∀ {nt args}, Expected nt args → UniqueGoal c nt args span

theorem UniqueSupplements.sub (h : UniqueSupplements c ts) (within : Interval ts us) :
    UniqueSupplements c us := fun i => h (within.trans i)

private theorem equal (a : FullyRefines c raw y) (b : FullyRefines c raw z)
    (ok : Spanned raw)
    (same : ∀ (i : Nat) (x u v : Node), raw.children[i]? = some x → y.children[i]? = some u →
      z.children[i]? = some v → Spanned x → Interval raw.span x.span → u = v) :
    y = z := by
  cases raw with
  | terminal | token =>
    cases a.refines
    cases b.refines
    rfl
  | production nt ts e xs =>
    obtain ⟨ys,rfl⟩ := Ecma262.Grammar.Refines.production_inv a.refines
    obtain ⟨zs,rfl⟩ := Ecma262.Grammar.Refines.production_inv b.refines
    have left := a.refines.childSpans
    have right := b.refines.childSpans
    change xs.map Node.span = ys.map Node.span at left
    change xs.map Node.span = zs.map Node.span at right
    apply congrArg (Node.production nt ts e)
    apply List.ext_getElem?
    intro i
    have l := congrArg (fun ns => ns[i]?) left
    have r := congrArg (fun ns => ns[i]?) right
    simp only [List.getElem?_map] at l r
    cases p : xs[i]? <;> cases q : ys[i]? <;> cases h : zs[i]? <;>
      simp only [p,q,h,Option.map_none,Option.map_some] at l r <;> try contradiction
    · rfl
    · obtain ⟨valid,region⟩ := interval_child ok (List.mem_of_getElem? p)
      exact congrArg some (same i _ _ _ p q h valid region)

/-- Determinism of all applicable supplemental grammar parses suffices
for the uniqueness of the fully refined tree. The induction decreases
through the resulting tree, including newly inserted replacements. -/
theorem refinement_unique (a : FullyRefines c raw y) (b : FullyRefines c raw z)
    (ok : Spanned raw) (det : UniqueSupplements c raw.span) : y = z := by
  induction y using childrenInduction generalizing raw z with
  | step tree ih =>
    apply equal a b ok
    intro i x u v old left right spanned interval
    have good := (complete_iff _).mp a.complete |>.2 _ (List.mem_of_getElem? left)
    have done := (complete_iff _).mp b.complete |>.2 _ (List.mem_of_getElem? right)
    have pu := child a old left
    have pv := child b old right
    unfold Child at pu pv
    cases req : request raw with
    | none =>
      rw [req] at pu pv
      exact ih u (List.mem_of_getElem? left) (raw := x) ⟨pu,good⟩ ⟨pv,done⟩ spanned (det.sub interval)
    | some r =>
      rw [req] at pu pv
      by_cases active : r.index = i
      · simp only [active,ite_true] at pu pv
        obtain ⟨rfl,member,p,sub⟩ := pu
        obtain ⟨_,_,q,other⟩ := pv
        have same := det interval member p q
        rw [←same] at other
        exact ih u (List.mem_of_getElem? left) (raw := root p) ⟨sub,good⟩ ⟨other,done⟩ (spanned_root p) (by rw [root_span];exact det.sub interval)
      · simp only [active,ite_false] at pu pv
        exact ih u (List.mem_of_getElem? left) (raw := x) ⟨pu,good⟩ ⟨pv,done⟩ spanned (det.sub interval)

end Ecma262.Runtime.SourceAgreement.Localization
