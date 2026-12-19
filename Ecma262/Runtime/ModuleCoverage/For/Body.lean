module

public import Ecma262.Runtime.ModuleCoverage.For.Declaration
public import Ecma262.Runtime.ModuleCoverage.While

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.For
open Grammar SourceCode ScriptSyntax AnnexC
open ExpressionCoverage (Within)
open StatementAudit (Origin)
open StatementAudit.ForLoops (Each Checked Supported isAnnex annex classicShape enumerationShape
    loopChild childrenKinds legalNames supportClassic supportEnumeration)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {src : Source} {n x : Node} {k : NT}
    {path : List Nat}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

/-- Recover the original production even for a loop nested inside
another loop or label. The syntactic check excludes a Return context. -/
theorem origin (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n (.production k ts ρ xs)) (off : ρ .Return = false)
    (kind : k = .ForStatement ∨ k = .ForInOfStatement) :
    StatementAudit.Origin (ModuleBody.cfg r) (.production k ts ρ xs) := by
  apply StatementAudit.Called.origin _ off (by rcases kind with rfl|rfl <;> decide)
  obtain ⟨_,found⟩ := loc
  have raw := Expressions.retained ok.parsed found
  generalize eq : Node.production k ts ρ xs = x at raw ⊢
  cases raw with
  | make p step mask => exact .mk p step mask

theorem solved (p : While.Code r opts false (.production .Statement ts ρ xs)) :
    Solved r opts path false .Statement (.production .Statement ts ρ xs) := by
  obtain ⟨b,ds,done,scope,names,_⟩ := p path
  refine ⟨_,done,.body ?_⟩
  unfold varDeclaredNames
  rw [scope]
  exact names.2

/-- Even a web module is strict. The initialized var-in form does not
occur and the body contributes its ordinary VarDeclaredNames. -/
theorem standard (origin : Origin (ModuleBody.cfg r) (.production k ts ρ xs))
    (kind : k = .ForStatement ∨ k = .ForInOfStatement) : isAnnex xs = false := by
  rcases kind with rfl|rfl
  · obtain ⟨head,test,inc,shape⟩ := classicShape origin
    rw [annex shape]
    rcases head with (_|_)|_|_ <;> cases test <;> cases inc <;> rfl
  · rcases enumerationShape origin with ⟨mode,form,shape⟩|⟨_,strict,_⟩
    · rw [annex shape]; cases mode <;> cases form <;> rfl
    · contradiction

theorem checked (ok : Accepted .module (sourceFeatures r opts) src n) (loc : Within n x) :
    Checked r opts (ModuleBody.cfg r) x := by
  obtain ⟨_,found⟩ := loc
  refine ⟨?_,(module_at ok found).expression,
    ((Supplemental.complete_iff _).mp (Expressions.valid ok found).complete).1⟩
  simpa [LoopAudit.accepted,ModuleBody.cfg,Entry.config,Entry.goal,sourceFeatures]
    using (module_at ok found).statement

theorem each (ok : Accepted .module (sourceFeatures r opts) src n)
    (origin : Origin (ModuleBody.cfg r) (.production k ts ρ xs))
    (loc : Within n (.production k ts ρ xs)) (kind : k = .ForStatement ∨ k = .ForInOfStatement)
    (supply : Operands.Supply r opts n)
    (allBodies : ∀ us σ ys, Node.production .Statement us σ ys ∈ xs →
      While.Code r opts false (.production .Statement us σ ys)) :
    Each r opts (ModuleBody.cfg r) (isAnnex xs) xs path 0 := by
  rw [standard origin kind]
  intro i nt us σ ys idx
  rw [Nat.zero_add]
  have mem := List.mem_of_getElem? idx
  have sub := (loc.child mem).position
  have site := Bindings.beginSite ok sub supply
  have m := loopChild origin kind mem
  simp only [childrenKinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,done,_⟩ := (supply _ sub).typed (by decide) (by decide) (site.input ok) (i::path) false
    exact ⟨_,done,.expr⟩
  · obtain ⟨_,done,_⟩ := (supply _ sub).typed (by decide) (by decide) (site.input ok) (i::path) false
    exact ⟨_,done,.rhs⟩
  · obtain ⟨_,done⟩ := site.init ok (i::path)
    exact ⟨_,done,.init⟩
  · exact solved (allBodies us σ ys mem)
  · exact vars ok site
  · exact lexical ok site
  · obtain ⟨_,done,data⟩ := (supply _ sub).typed (by decide) (by decide) (site.input ok) (i::path) false
    exact ⟨_,done,.ref data.target⟩
  · obtain ⟨_,done⟩ := (supply _ sub).pattern (site.input ok) (i::path)
    exact ⟨_,done,.assign⟩
  · exact binding ok site
  · exact declaration ok site (fun _ => legalNames origin kind (checked ok loc) mem rfl)
  · obtain ⟨_,names,done⟩ := site.id ok (i::path)
    exact ⟨_,done,.id names⟩

theorem loop (ok : Accepted .module (sourceFeatures r opts) src n)
    (origin : Origin (ModuleBody.cfg r) (.production k ts ρ xs))
    (loc : Within n (.production k ts ρ xs)) (kind : k = .ForStatement ∨ k = .ForInOfStatement)
    (supply : Operands.Supply r opts n)
    (allBodies : ∀ us σ ys, Node.production .Statement us σ ys ∈ xs →
      While.Code r opts false (.production .Statement us σ ys)) (path : List Nat) :
    Supported r opts (ModuleBody.cfg r) (.production k ts ρ xs) path := by
  have all := each (path := path) ok origin loc kind supply allBodies
  rcases kind with rfl|rfl
  · exact supportClassic origin (checked ok loc) all
  · exact supportEnumeration origin (checked ok loc) all

/-- A possibly labelled chain of for loops, ending in any body
recognized by the independent module statement check. None of the
for headers are filtered by declaration kind or operand shape. -/
def shape (outer : Bool) : Node → Bool
  | x@(.production .Statement _ _ [.production .BreakableStatement _ _
      [.production .IterationStatement _ _ [.production k _ τ ys]]]) =>
    if k == .ForStatement || k == .ForInOfStatement then
      !τ .Return && ys.attach.all fun y =>
        y.val.symbol != some .Statement || shape false y.val
    else !outer && While.shape false x
  | .production .Statement _ _ [.production .LabelledStatement _ _
      [.production .LabelIdentifier ..,.terminal delimiter,
        .production .LabelledItem _ _ [body@(.production .Statement ..)]]] =>
    spelling delimiter == [58] && shape outer body
  | x => !outer && While.shape false x
termination_by x => sizeOf x
decreasing_by
  all_goals
    subst_vars
    try have h := List.sizeOf_lt_of_mem y.property
    simp
    omega

def supported : Node → Bool
  | .production .StatementListItem _ _ [stmt@(.production .Statement ..)] => shape true stmt
  | _ => false

end Ecma262.Runtime.ModuleCoverage.For
