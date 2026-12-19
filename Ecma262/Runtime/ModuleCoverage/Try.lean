module

public import Ecma262.Runtime.ModuleCoverage.Try.Arms

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Try
open Grammar SourceCode ScriptSyntax LoopAudit ExportAudit
open ExpressionCoverage (Within)
open StatementAudit.Exceptions (simpleTree projected terminal)
open DeclarationAudit (children_cons children_nil)
open TryAudit (Arms)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x : Node}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    {a : Article} {articles : List Article} {i : Nat}

/-- The test inspects the try statement's arms only. Operand support
is provided once for the whole module, independently of this test. -/
def supported : Node → Bool
  | .production .StatementListItem _ _ [.production .Statement _ _
      [x@(.production .TryStatement ..)]] => simpleTree x
  | _ => false

/-- All three productions compile to the verified TryAudit execution
relation. This retains catch initialization failure and finally's
replacement of an earlier completion, in addition to the jump flags. -/
theorem installed (ok : Accepted .module (sourceFeatures r opts) src n)
    (supply : Operands.Supply r opts n) (site : Site r n (.production .TryStatement ts ρ xs))
    (path : List Nat) :
    ∃ (body : ScriptBody) (arms : Arms),
      compile r opts (.production .TryStatement ts ρ xs) path (ModuleBody.cfg r) false =
        .ok (.body (arms.program body)) ∧
      Good (arms.program body) ∧
      ∀ δ, ReferenceRecords.run δ ((arms.program body).run r) = arms.effect δ r body := by
  obtain ⟨row,m,h⟩ := projected (StatementAudit.Bindings.retained site.original) (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  all_goals
    cases h
    rename_i kw t
    cases t
    rename_i _ t
    obtain ⟨body,locals,done,_,_,br,ct⟩ := arm ok supply
      (site.child (i := 1) (by decide) rfl) (1::path)
    cases t
    rename_i _ rest
  · cases rest
    obtain ⟨h,p,caught,⟨br',ct'⟩,valid⟩ := handler ok supply
      (site.child (i := 2) (by decide) rfl) (2::path)
    refine ⟨body,.caught h p,TryAudit.compile_try (locals := locals) ?_,?_,
      fun _ => TryAudit.run_program valid⟩
    · exact children_cons (terminal kw) (children_cons done (children_cons caught children_nil))
    · simp [Good,Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list,
        br,ct,br',ct']
  · cases rest
    obtain ⟨f,cleanup,br',ct'⟩ := finalizer ok supply
      (site.child (i := 2) (by decide) rfl) (2::path)
    refine ⟨body,.cleanup f,TryAudit.compile_try (locals := locals) ?_,?_,
      fun _ => TryAudit.run_program True.intro⟩
    · exact children_cons (terminal kw) (children_cons done (children_cons cleanup children_nil))
    · simp [Good,Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list,
        br,ct,br',ct']
  · cases rest with
    | call _ t =>
      cases t
      obtain ⟨h,p,caught,⟨br',ct'⟩,valid⟩ := handler ok supply
        (site.child (i := 2) (by decide) rfl) (2::path)
      obtain ⟨f,cleanup,br'',ct''⟩ := finalizer ok supply
        (site.child (i := 3) (by decide) rfl) (3::path)
      refine ⟨body,.both h p f,TryAudit.compile_try (locals := locals) ?_,?_,
        fun _ => TryAudit.run_program valid⟩
      · exact children_cons (terminal kw) (children_cons done (children_cons caught
          (children_cons cleanup children_nil)))
      · simp [Good,Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list,
          br,ct,br',ct',br'',ct'']

theorem item_body (ok : Accepted .module (sourceFeatures r opts) src n)
    (loc : Within n x)
    (source : StatementAudit.Chain (ModuleBody.cfg r) (StatementAudit.Origin (ModuleBody.cfg r))
      .StatementListItem x)
    (supply : Operands.Supply r opts n) (test : supported x = true) :
    Bindings.Body r opts x := by
  unfold supported at test
  split at test
  · cases source with
    | base => contradiction
    | wrap _ _ statement =>
      cases statement with
      | base => contradiction
      | wrap _ _ inner =>
        cases inner with
        | wrap impossible => contradiction
        | base _ original =>
          have sub := ((loc.child (.head _)).position.child (.head _)).position
          apply Bindings.Body.wrap _ (by decide)
          apply Bindings.Body.wrap _ (by decide)
          intro path
          obtain ⟨_,_,compiled,good,_⟩ := installed ok supply ⟨sub,original,test⟩ path
          exact ⟨_,compiled,good⟩
  · contradiction

theorem ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (supply : Operands.Supply r opts n) (test : supported a.node = true) : Ready r opts i a := by
  obtain ⟨⟨_,item⟩,found⟩ := Expressions.at_item doc member
  cases item with
  | imported => contradiction
  | exported decl => cases decl <;> contradiction
  | ordinary =>
    have code := item_body ok ⟨_,found⟩ (Simple.ordinary ok doc member) supply test
    exact ⟨⟨_,_,_,rfl⟩,code.statement ok ⟨_,found⟩ rfl⟩

end Ecma262.Runtime.ModuleCoverage.Try
