module

public import Ecma262.Runtime.SourceAgreement
public import Ecma262.Runtime.SourceRejection

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement
open Grammar ASI SourceCode SourceRejection

variable {entry : Entry} {f : Features} {src : Source}

/-- The remaining cross-parse question is exactly whether ordinary
static semantics can reject an alternative to some accepted parse. -/
theorem agreement_iff : Agreement entry f src ↔
    ∀ {t u}, Accepted entry f src t → RefinedText (entry.config f) entry.goal [] src u →
      check entry f u ≠ .error .syntaxError := by
  constructor
  · intro h _ _ ok parse; exact (h ok parse).1
  · exact fun h _ _ ok parse => ⟨h ok parse,regular_expression_agreement ok parse⟩

/-- A disagreement of two static checks on identical source. This does
not require ordinary successful checks on the regular expressions. -/
def StaticConflict (entry : Entry) (f : Features) (src : Source) :=
  ∃ t u, RefinedText (entry.config f) entry.goal [] src t ∧
    RefinedText (entry.config f) entry.goal [] src u ∧
    check entry f t = .ok () ∧ check entry f u = .error .syntaxError

/-- Regular-expression validity can be established or refuted once on
any primary parse, even if it still has outstanding cover obligations. -/
theorem conflict_iff (anchor : Text (entry.config f) entry.goal [] src t) :
    ¬Agreement entry f src ↔ SourceSuccess.patterns f.annexB t ∧ StaticConflict entry f src := by
  have syn : LexicalAudit.syntactic entry.goal = true := by cases entry <;> rfl
  rw [agreement_iff]
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    apply no
    intro x y ok parsed err
    exact absent ⟨(patterns_iff syn ok.parsed.text anchor _).mp ok.patterns.2,
      x,y,ok.parsed,parsed,ok.errors,err⟩
  · rintro ⟨patterns,x,y,px,py,g,b⟩ agreement
    exact agreement (SourceSuccess.accepted px g ((patterns_iff syn anchor px.text _).mp patterns)) py b

theorem no_conflict (none : ¬StaticConflict entry f src) : Agreement entry f src := by
  apply agreement_iff.mpr
  intro x y ok parsed err
  exact none ⟨x,y,ok.parsed,parsed,ok.errors,err⟩

end Ecma262.Runtime.SourceAgreement
