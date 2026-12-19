module

public import Ecma262.Runtime.StatementAudit.SiteInfo
public import Ecma262.Runtime.SourceAgreement.Localization.Layouts

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar SourceCode ASI SourceAgreement.Localization Layouts

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {c : Config} {nt k : NT}
  {ts : Grammar.Stream} {ρ : Env} {xs ys : List Node} {s : Site} {x y n : Node}

/-- A called nonterminal with its original derivation. Supplemental
parsing can change its children and ASI can shorten its span. -/
inductive Called (c : Config) : Node → Prop where
  | mk (licensed : Licensed c childKind env u suffix ns)
      (step : Refines c (.production childKind u env ns) refined) (marks : List Bool) :
      Called c (restoreSpans marks refined)

theorem Called.origin (h : Called c (.production k ts ρ xs)) (off : ρ .Return = false)
    (ok : k ≠ .ReturnStatement) : Origin c (.production k ts ρ xs) := by
  generalize eq : Node.production k ts ρ xs = n at h
  cases h with
  | @mk nt env _ _ _ _ p step marks =>
    have tags : k = nt ∧ ρ = env := by cases step <;> cases eq <;> exact ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := tags
    exact ⟨_,_,marks,.licensed p ok off,step,rfl⟩

/-- Direct child categories, including inherited grammar flags. The
right-hand side is one of the expansions of the generated rule. -/
structure Layout (c : Config) (nt : NT) (env : Env) (children : List Node) : Prop where
  row : ∃ atoms ∈ rows c nt, children.map tag = atoms.map (symbol c env)
  calls : ∀ x ∈ children, ∀ k t ρ ns, x = .production k t ρ ns → Called c x

theorem preserve_children (fit : Fits c ρ atoms xs) (step : RefinesChildren c xs ys)
    (marks : List Bool) :
    let children := LegacyAudit.restored marks ys
    children.map tag = atoms.map (symbol c ρ) ∧
      ∀ x ∈ children, ∀ k t v ns, x = .production k t v ns → Called c x := by
  induction fit generalizing ys marks with
  | done => cases step;exact ⟨rfl,by simp [LegacyAudit.restored]⟩
  | word _ _ ih | token _ ih =>
    cases step with
    | cons a b =>
      cases a
      obtain ⟨tags,calls⟩ := ih b (marks.drop 1)
      refine ⟨?_,?_⟩
      · change _ :: _ = _ :: _
        exact congrArg (_ :: ·) tags
      · intro x m k t v ns eq
        cases m with
        | head => contradiction
        | tail _ mem => exact calls _ mem _ _ _ _ eq
  | call _ p _ ih =>
    cases step with
    | @cons x z _ _ a b =>
      obtain ⟨tags,calls⟩ := ih b (marks.drop z.span.length)
      refine ⟨?_,?_⟩
      · simp only [LegacyAudit.restored,List.map_cons,tags]
        cases a <;> rfl
      · intro x m k t v ns eq
        cases m with
        | head => exact .mk p a marks
        | tail _ mem => exact calls _ mem _ _ _ _ eq

theorem unchanged (xs : List Node) : RefinesChildren c xs xs := RefinesChildren.refl c xs

theorem Origin.layout (origin : Origin c (.production nt ts ρ xs))
    (m : nt ∈ leaves) (ordinary : nt ≠ .ForInOfStatement) : Layout c nt ρ xs := by
  obtain ⟨u,rest,ns,z,marks,lic,step,eq⟩ := origin.invert
  have syn : LexicalAudit.syntactic nt = true := by
    simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_ <;> subst nt <;> rfl
  obtain ⟨atoms,member,fit⟩ := Layouts.layout syn lic
  have kids : ∃ ys, z = .production nt u ρ ys ∧ RefinesChildren c ns ys := by
    cases step with
    | unchanged => exact ⟨_,rfl,unchanged _⟩
    | production below => exact ⟨_,rfl,below⟩
    | assignment _ _ ctx =>
      simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_ <;> subst nt <;>
        first | contradiction | simp [Supplemental.assignmentContext] at ctx
    | _ => contradiction
  obtain ⟨ys,rfl,below⟩ := kids
  rw [LegacyAudit.production] at eq
  cases eq
  obtain ⟨tags,calls⟩ := preserve_children fit below marks
  exact ⟨⟨_,member,tags⟩,calls⟩

end Ecma262.Runtime.StatementAudit
