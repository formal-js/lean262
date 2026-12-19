module

public import Ecma262.Grammar.IdentifierEarlyAuditRoles
public import Ecma262.Runtime.StrictMode.Traversal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! §§12.7, 13.1. A contextual word may have different grammatical
availability in parameter and jump positions. Any generated parse
which exists is checked against its actual decoded spelling. -/

namespace Ecma262.Grammar.IdentifierEarlyAudit
open IdentifierNames TokenAudit TokenAudit.EscapedName
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {c : Config} {nt : NT} {ρ : Env} {b : Bool}
  {src xs ys ps qs part tail : Source} {p : CodePoint} {t : Token}

open SourceCode StrictMode
open Runtime.AnnexC (occurrence checked_at sequence_ok)

variable {entry : Entry} {features : Features} {tree node : Node} {path : List Nat}
  {strict goal : Bool} {ts : Stream} {kids : List Node}

structure Valid (kind : NT) (env : Env) (strict goal : Bool) (node : Node) : Prop where
  spelling : ∃ ps, identifierCodePoints node = some ps ∧
      Permitted kind env strict goal (ps.map Fin.val) ∧ (ps.flatMap UTF16.encode).length < 2^53

theorem Valid.from_primary (role : nt ∈ roles)
    (ok : ExpressionErrors.checkPrimary strict goal false (.production nt ts ρ kids) = .ok ()) :
    Valid nt ρ strict goal (.production nt ts ρ kids) := by
  cases read : identifierCodePoints (.production nt ts ρ kids) with
  | none =>
    simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at role
    rcases role with rfl|rfl|rfl <;>
      simp only [ExpressionErrors.checkPrimary,validIdentifier,read] at ok <;> contradiction
  | some ps => exact ⟨ps,read,(primary role read).mp ok⟩

/-- Every role occurrence of an accepted script, module, direct or
indirect eval satisfies all five contextual restrictions. This includes
escaped labels, nested parameter patterns, strict function names, and
the supplemental parameters of a covered async arrow. -/
theorem accepted (ok : Accepted entry features src tree) (role : nt ∈ roles)
    (site : occurrence tree path = some (.production nt ts ρ kids))
    (mode : isStrict entry.origin tree path = some strict) :
    Valid nt ρ strict (entry.config features).moduleGoal (.production nt ts ρ kids) := by
  have pass := ok.patterns.1
  have ready := ok.parsed.complete
  have stable := Supplemental.normalize_complete ready
  unfold ExpressionErrors.check at pass
  simp only [stable,ready,ite_true,Ecma262.Runtime.AnnexC.entry_strict] at pass
  have checked := checked_at pass site mode
  split at checked
  · exact Valid.from_primary role checked
  · contradiction

theorem Valid.string (v : Valid nt ρ strict goal node) :
    ∃ name, identifierStringValue node = some name := by
  obtain ⟨ps,points,_,bound⟩ := v.spelling
  exact ⟨⟨_,bound⟩,(string_iff points).mpr rfl⟩

theorem Valid.excludes (v : Valid nt ρ strict goal node)
    (points : identifierCodePoints node = some ps) :
    (strict → ps.map Fin.val ∉ strictReserved) ∧
    (strict → nt = .BindingIdentifier → ps.map Fin.val ∉ bindingWords) ∧
    (strict ∨ ρ .Yield → ps.map Fin.val ≠ yieldWord) ∧
    (goal ∨ ρ .Await → ps.map Fin.val ≠ awaitWord) ∧
    (ps.map Fin.val ∈ ReservedWord → ps.map Fin.val = yieldWord ∨ ps.map Fin.val = awaitWord) := by
  obtain ⟨_,pts,⟨y,a,words,bind,reserved⟩,_⟩ := v.spelling
  cases Option.some.inj (points.symm.trans pts)
  exact ⟨words,bind,fun _ _ => by grind,fun _ _ => by grind,reserved⟩

/-- In modules `await` is forbidden even when the local production
resets Await inside a nested ordinary function. -/
theorem module_await (ok : Accepted .module features src tree) (role : nt ∈ roles)
    (site : occurrence tree path = some (.production nt ts ρ kids))
    (points : identifierCodePoints (.production nt ts ρ kids) = some ps) :
    ps.map Fin.val ≠ awaitWord := by
  have v := accepted ok role site (Runtime.AnnexC.inherited site false)
  exact (v.excludes points).2.2.2.1 (.inl rfl)

end Ecma262.Grammar.IdentifierEarlyAudit
