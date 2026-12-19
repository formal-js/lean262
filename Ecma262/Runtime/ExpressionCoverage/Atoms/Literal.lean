module

public import Ecma262.Runtime.ExpressionCoverage.Typed
public import Ecma262.Runtime.LiteralAudit.Translation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Atoms
open Grammar ASI StrictMode ScriptSyntax LoopAudit StatementAudit.Bindings LiteralAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {ctx : Context} {c : Config} {x y : Node} {nt : NT} {ts : Grammar.Stream}
  {t : Token} {ρ : Env}

/-- A token of Literal is never replaced by a supplemental production.
Its lexical subtree uses code-point spans, untouched by ASI. -/
private theorem restore_literal (h : Literal c x) (refine : Refines c x y) (mask : List Bool) :
    Literal c (restoreSpans mask y) := by
  cases h with
  | @token span env nt t k p =>
    generalize eq : [Node.token nt t [root p]] = xs at refine
    cases refine with
    | unchanged => cases eq; exact .token k p
    | production children =>
      cases eq
      cases children with
      | cons first last => cases first; cases last; exact .token k p
    | assignment _ _ use => simp [Supplemental.assignmentContext] at use

theorem literal_parse (p : Retained c .Literal x) : Literal c x := by
  cases p with
  | @make ρ ts _ _ _ lic step mask =>
    obtain ⟨row,m,_,_,d,rfl⟩ := lic
    exact restore_literal (ofRule ts row m d) step mask

theorem literal_program (member : nt ∈ kinds) (p : Parse ctx.grammar nt [] (input t.text))
    (ok : Valid ctx (.production .Literal ts ρ [.token nt t [root p]])) :
    ∃ data, Meaning ctx.grammar nt (t.text.map Fin.val) data ∧
      ∀ path tail, compile ctx.realm ctx.opts (.production .Literal ts ρ [.token nt t [root p]])
        path ctx.cfg tail = .ok (.expr {code := data.code ctx.realm.options.roundUp}) := by
  have here := (ok.every [0] (.token nt t [root p]) ctx.cfg.strict rfl (by
    simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl <;> cases ctx.cfg.strict <;> rfl)).2
  rw [lexical_check member] at here
  obtain ⟨data,meaning,translates⟩ := LiteralAudit.token member t p
  have spine : Spine nt t (root p) (.production .Literal ts ρ [.token nt t [root p]]) :=
    .layer (by decide) .atom
  refine ⟨data,meaning,fun path tail => ?_⟩
  rw [compile,Spine.script member spine (translates ctx.realm)]
  unfold issue
  split at here
  · contradiction
  · exact ite_eq_right (by assumption)

theorem literal (p : Input ctx .Literal x) : Typed ctx x := by
  intro path tail
  obtain ⟨generated,valid⟩ := p
  cases literal_parse generated with
  | token k parse =>
    obtain ⟨_,_,out⟩ := literal_program k parse valid
    exact ⟨_,out path tail,rfl,rfl,rfl⟩

end Ecma262.Runtime.ExpressionCoverage.Atoms
