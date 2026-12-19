module

public import Ecma262.Runtime.SourceAgreement.Shape
public import Ecma262.Runtime.SourceAgreement.Localization.Projection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAuditMask

open Grammar ASI SourceAgreement

variable {c : Config} {nt : NT} {args : List Argument} {ρ : Env}
    {xs : List Node} {ts rest : Grammar.Stream} {x : Node} {marks other : List Bool}

theorem written_take (ts : Grammar.Stream) (m : List Bool) :
    written (m.take ts.length) ts = written m ts := by
  induction ts generalizing m with
  | nil => cases m <;> rfl
  | cons t ts ih =>
    cases m with
    | nil => rfl
    | cons b bs => cases b <;> simp [written,ih]

private def Local (x : Node) : Prop :=
  ∀ {m n : List Bool}, m.take x.span.length = n.take x.span.length →
    restoreSpans m x = restoreSpans n x

/-- This is the child fold of restoreSpans itself. The residual mask can
differ, so compare the accumulated nodes only. -/
private def accumulated (xs : List Node) (m : List Bool) (rev : List Node) :=
  ((xs.zip (xs.map fun x => fun mask => restoreSpans mask x)).foldl
      (fun (rest,acc) (child,f) => (rest.drop child.span.length,f rest :: acc))
      (m,rev)).2

private theorem forest (xs : List Node) (rev : List Node) (each : ∀ x ∈ xs, Local x)
    (same : marks.take (xs.flatMap Node.span).length = other.take (xs.flatMap Node.span).length) :
    accumulated xs marks rev = accumulated xs other rev := by
  induction xs generalizing marks other rev with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append] at same
    have head := congrArg (List.take x.span.length) same
    simp only [List.take_take,Nat.min_eq_left (Nat.le_add_right _ _)] at head
    have first := each x (.head _) head
    have tail : (marks.drop x.span.length).take (xs.flatMap Node.span).length =
        (other.drop x.span.length).take (xs.flatMap Node.span).length := by
      rw [List.take_drop,List.take_drop,same]
    change accumulated xs (marks.drop x.span.length) (restoreSpans marks x :: rev) =
      accumulated xs (other.drop x.span.length) (restoreSpans other x :: rev)
    rw [first]
    exact ih _ (fun y h => each y (.tail _ h)) tail

/-- A syntactic production uses exactly its own window of the virtual
semicolon mask. The lexical subtree of a token is in a different alphabet
and is left intact. No assumption on bits outside the window is needed. -/
theorem same_window (ok : Spanned x)
    (same : marks.take x.span.length = other.take x.span.length) :
    restoreSpans marks x = restoreSpans other x := by
  suffices Local x from this same
  clear same
  induction ok with
  | terminal | token => intros _ _ _;rfl
  | @production ts xs nt env span _ ih =>
    intro m n eq
    change m.take ts.length = n.take ts.length at eq
    have word : written m ts = written n ts := by
      rw [← written_take ts m,eq,written_take]
    have children := forest xs [] ih (by rw [span]; exact eq : m.take (xs.flatMap Node.span).length =
        n.take (xs.flatMap Node.span).length)
    unfold restoreSpans
    rw [Node.fold,Supplemental.fold_children]
    change Node.production nt (written m ts) env (accumulated xs m []).reverse =
      Node.production nt (written n ts) env (accumulated xs n []).reverse
    rw [word,children]

theorem spanned (ok : Spanned x) (enough : x.span.length ≤ marks.length)
    (remainder : List Bool) :
    restoreSpans (marks ++ remainder) x = restoreSpans marks x :=
  same_window ok (List.take_append_of_le_length enough)

theorem restore (d : Parse c nt args ts) (refined : FullyRefines c (root d) x)
    (len : marks.length = x.span.length) (remainder : List Bool) :
    restoreSpans (marks ++ remainder) x = restoreSpans marks x :=
  spanned ((spanned_root d).refines refined.refines) (Nat.le_of_eq len.symm) remainder

theorem licensed (p : Localization.Licensed c nt ρ ts rest xs)
    (refined : Refines c (.production nt ts ρ xs) x)
    (len : marks.length = x.span.length) (remainder : List Bool) :
    restoreSpans (marks ++ remainder) x = restoreSpans marks x := by
  have ok : Spanned (.production nt ts ρ xs) := by
    obtain ⟨_,_,_,_,d,rfl⟩ := p
    exact .production (List.append_cancel_right d.forest_span) (forest_spanned d)
  exact spanned (ok.refines refined) (Nat.le_of_eq len.symm) remainder

end Ecma262.Runtime.DynamicEarlyAuditMask
