module

public import Ecma262.Runtime.SourceAgreement.Localization.ClassElements.Syntax

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ClassElements
open Grammar Layouts Statements

/-- Any two licensed class elements beginning at the same token have
exactly the same extent. No assumption on the following token is needed.
For example a legal method may itself be named "finally". -/
theorem prefix_unique (p : Licensed c .ClassElement env xs rest left)
    (q : Licensed c .ClassElement env' ys suffix right)
    (stream : xs ++ rest = ys ++ suffix) : xs = ys ∧ rest = suffix := by
  obtain rfl := (cut p).unique (cut q) stream
  exact ⟨rfl,List.append_cancel_left stream⟩

/-- The entire list of element widths is determined, even for mixed
empty elements, fields, methods and static initialization blocks. -/
theorem widths (p : Segments c .ClassElement rest ts ns)
    (q : Segments c .ClassElement rest ts ms) : ns = ms := by
  induction p generalizing ms with
  | nil =>
    generalize eq : ([] : Stream) = ts at q
    cases q with
    | nil => rfl
    | more h _ =>
      have pos := Switch.positive h rfl
      cases (List.append_eq_nil_iff.mp eq.symm).1
      exact (Nat.lt_irrefl _ pos).elim
  | @more _ left right _ ks p _ ih =>
    generalize eq : left ++ right = ts at q
    cases q with
    | nil =>
      have pos := Switch.positive p rfl
      cases (List.append_eq_nil_iff.mp eq).1
      exact (Nat.lt_irrefl _ pos).elim
    | more h more =>
      have stream := congrArg (· ++ rest) eq
      simp only [List.append_assoc] at stream
      obtain ⟨rfl,_⟩ := prefix_unique p h stream
      cases List.append_cancel_left eq
      rw [ih more]

theorem stable : Statements.Stable .ClassElementList := by
  intro c _ _ _ _ _ p q
  have grammar : rows c .ClassElementList =
      listRows .ClassElementList .ClassElement [.pass .Yield,.pass .Await] := rfl
  obtain ⟨_,_,a,f,b⟩ := segment p rfl grammar
  obtain ⟨_,_,u,g,v⟩ := segment q rfl grammar
  obtain ⟨rfl,rfl⟩ := List.cons.inj (widths a u)
  exact ⟨f.tags.trans g.tags.symm,b.trans v.symm⟩

theorem excludes : ¬Reachable.Diverges c w .ClassElementList := stable.excludes

end Ecma262.Runtime.SourceAgreement.Localization.ClassElements
