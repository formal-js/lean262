module

public import Ecma262.Grammar.Chart.Prefix.Walk
public import Ecma262.Grammar.ASI.Restricted

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix.Await
open ASI Restricted Levels

/-- Look backward for the opening await. A semicolon at relative
depth zero or an unmatched opening brace blocks all earlier candidates.
A semicolon inside a function or a class body does not. The actual
cover allows the entire UnaryExpression after await. -/
def search (depth : Int) : Stream → Bool
  | [] => false
  | t :: more =>
    let (low,delta) := label .brace t
    let earlier := depth - delta
    if low ≤ earlier then
      (earlier == 0 && t.text.map Fin.val == awaitWord) || search earlier more
    else false

private theorem rewind (trail : Walk .brace x y ts)
    (found : search x rest) : search y (ts.reverse ++ rest) := by
  induction trail generalizing rest with
  | nil => exact found
  | @cons t i j tokens ok _ ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih
    simp only [search,Int.add_sub_cancel,ok,↓reduceIte,found,Bool.or_true]

private theorem monotone (found : search n ts) (us : Stream) :
    search n (ts ++ us) := by
  induction ts generalizing n with
  | nil => contradiction
  | cons t ts ih =>
    simp only [List.cons_append,search] at found ⊢
    split at found
    · rename_i good
      rw [ite_eq_left good]
      exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp found).imp_right (fun h => ih h))
    · contradiction

private theorem cover (d : Derives c env [.call .CoverAwaitExpressionAndAwaitUsingDeclarationHead args]
    (part ++ rest) rest) : search 0 part.reverse := by
  have balanced := walk (k := .brace) (x := 0) (y := 0) d rfl rfl
  obtain ⟨d⟩ := d
  generalize e : part ++ rest = ts at d
  cases d with
  | @call _ r _ _ chunk _ _ _ mem _ sub _ next =>
    cases next
    have one : part = chunk := List.append_cancel_right e
    subst chunk
    change r ∈ rulesCoverAwaitExpressionAndAwaitUsingDeclarationHead at mem
    obtain rfl := List.mem_singleton.mp mem
    generalize f : part ++ rest = xs at sub
    cases sub with
    | @word _ _ _ _ _ u hit next =>
      cases part with
      | nil =>
        obtain ⟨_,tail⟩ := next.suffix
        simp only [List.nil_append] at f
        have := congrArg List.length f
        rw [List.length_cons,tail,List.length_append] at this
        omega
      | cons v vs =>
        obtain rfl := (List.cons.inj f).1
        cases balanced with
        | cons _ trail =>
          rw [List.reverse_cons]
          apply rewind trail
          simp only [search,label,hit]
          rfl

def warning (before : Stream) : Bool :=
  before.getLast?.any (fun t => keyword (t.text.map Fin.val)) || search 0 before.reverse

def possible (before : Stream) (t : Token) : Bool := punct (t.text.map Fin.val) || warning before

private theorem contains_await (found : search n ts) :
    ts.any (fun t => t.text.map Fin.val == awaitWord) := by
  induction ts generalizing n with
  | nil => contradiction
  | cons t ts ih =>
    simp only [search] at found
    split at found
    · exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp found).imp
        (fun h => (Bool.and_eq_true_iff.mp h).2) (fun h => ih h))
    · contradiction

/-- No fallback query is introduced at a position which the earlier
keyword-only screen already certified was unrestricted. -/
theorem refines (keep : possible before t) : Restricted.possible before t := by
  rcases Bool.or_eq_true_iff.mp keep with mark|warn
  · exact Bool.or_eq_true_iff.mpr (.inr mark)
  apply Bool.or_eq_true_iff.mpr
  left
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp warn with key|seen
  · exact .inr key
  · left
    simpa using contains_await seen

private theorem triggered (past : Derives c env [a] (part ++ rest) rest)
    (ok : signal a) : warning part := by
  cases a <;> try contradiction
  case word w =>
    obtain ⟨u,eq,hit⟩ := Notation.word_iff.mp past
    have one : part = [u] := List.append_cancel_right eq
    simp [one,warning,hit,show keyword w = true from ok]
  case call nt args =>
    have eq : nt = .CoverAwaitExpressionAndAwaitUsingDeclarationHead := beq_iff_eq.mp ok
    subst nt
    exact Bool.or_eq_true_iff.mpr (.inr (cover past))

private theorem append (part : Stream) (ok : possible before t) : possible (part ++ before) t := by
  rcases Bool.or_eq_true_iff.mp ok with terminal|warn
  · exact Bool.or_eq_true_iff.mpr (.inl terminal)
  apply Bool.or_eq_true_iff.mpr
  right
  rcases Bool.or_eq_true_iff.mp warn with last|seen
  · cases before with
    | nil => contradiction
    | cons t ts =>
      apply Bool.or_eq_true_iff.mpr
      left
      simpa [List.getLast?_append,List.getLast?_cons] using last
  · apply Bool.or_eq_true_iff.mpr
    right
    rw [List.reverse_append]
    exact monotone seen _

private theorem reached (path : Reaches c t rest env parent body before role gap kind)
    (ok : guarded lead body) (hit : gap = true) :
    possible before t ∨ (lead = true ∧ before = []) := by
  induction path generalizing lead with
  | word | token => contradiction
  | prior past _ ih =>
    obtain ⟨_,tail⟩ := Bool.and_eq_true_iff.mp ok
    rcases ih tail hit with yes|⟨trigger,rfl⟩
    · exact .inl (append _ yes)
    · left
      apply Bool.or_eq_true_iff.mpr
      right
      simpa only [List.append_nil] using triggered past trigger
  | @take _ _ a _ _ _ _ _ _ ih =>
    have safe : guarded false [a] := by cases a <;> rfl
    exact .inl ((ih safe hit).resolve_right (by simp))
  | call mem _ _ _ ih =>
    exact .inl ((ih (List.all_eq_true.mp (rules c _) _ mem) hit).resolve_right (by simp))
  | @restricted _ _ a _ _ _ first =>
    cases lead
    · left
      apply Bool.or_eq_true_iff.mpr
      left
      have checkGap := (Bool.and_eq_true_iff.mp ok).1
      cases a <;> try contradiction
      generalize e : ([] : Stream) = pre at first
      cases first with
      | word eq => rw [eq]; exact checkGap
      | prior past next => cases next
    · exact .inr ⟨rfl,rfl⟩

theorem necessary (hit : restrictedToken c goal args before t rest) : possible before t := by
  obtain ⟨_,_,path⟩ := hit
  exact (reached (lead := false) path rfl rfl).resolve_right (by simp)

end Ecma262.Grammar.Chart.Prefix.Await
