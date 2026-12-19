module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Arms

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {close : Bool} {ps : List ScriptBody} {b : ScriptBody}


open StatementAudit.Exceptions (projected terminal)
open DeclarationAudit (children_cons children_nil)
open TryAudit (Arms)
variable {ls : Grammar.Stream} {γ : Env} {children : List Node}
    {a d : ScriptBody}

def Contribution (x : Node) (ds : List IR.VarDecl) :=
  ∃ ns, namesOnly x ns ∧ While.Exported ns ds

private def merge (a b : Declarations.Result) : Declarations.Result := do
  return (← a).append (← b)

private def varsOnly (a : Declarations.Result) : Declarations.Result := do
  return .same (← a).normal.onlyVars

theorem pair (left : Facts close (.production .Block vs τ ys) a)
    (right : Facts close (.production k ws υ zs) b)
    (kind : k = .Catch ∨ k = .Finally) :
    Contribution (.production .TryStatement us σ
      [.terminal kw,.production .Block vs τ ys,.production k ws υ zs])
      (a.variables ++ b.variables) := by
  obtain ⟨l,sl,vl⟩ := left.exports
  obtain ⟨q,sq,vq⟩ := right.exports
  refine ⟨_,?_,vl.append vq⟩
  unfold namesOnly
  rcases kind with rfl|rfl
  all_goals
    change varsOnly (merge (scopes _) (scopes _)) = _
    rw [sl,sq]; rfl

theorem triple (left : Facts close (.production .Block vs τ ys) a)
    (middle : Facts close (.production .Catch ws υ zs) b)
    (right : Facts close (.production .Finally ls γ children) d) :
    Contribution (.production .TryStatement us σ
      [.terminal kw,.production .Block vs τ ys,.production .Catch ws υ zs,.production .Finally ls γ children])
      (a.variables ++ b.variables ++ d.variables) := by
  obtain ⟨l,sl,vl⟩ := left.exports
  obtain ⟨m,sm,vm⟩ := middle.exports
  obtain ⟨q,sq,vq⟩ := right.exports
  refine ⟨_,?_,(vl.append vm).append vq⟩
  unfold namesOnly
  change varsOnly (merge (merge (scopes _) (scopes _)) (scopes _)) = _
  rw [sl,sm,sq]; rfl

theorem wrap
    (code : ∀ path, ∃ body arm,
      compile r opts (.production .TryStatement us σ xs) path (ModuleBody.cfg r) false =
        .ok (.body (Arms.program arm body)) ∧
      Contribution (.production .TryStatement us σ xs) (Arms.program arm body).variables ∧
      (close → Good (Arms.program arm body))) :
    While.Code r opts close (.production .Statement ts ρ [.production .TryStatement us σ xs]) := by
  intro path
  obtain ⟨body,arm,run,⟨ds,sc,exp⟩,flags⟩ := code (0::path)
  refine ⟨arm.program body,ds,?_,?_,exp,exp.clean rfl rfl,flags⟩
  · rw [compile_wrapper (by decide)]
    exact run
  · unfold namesOnly at *
    change (do return Scopes.same (← scopes _).normal.onlyVars : Declarations.Result) = _
    rw [sc]; rfl

structure Children (r : Realm) (opts : Options) (close : Bool) (xs : List Node) : Prop where
  block : BlockChildren r opts close xs
  handler : ∀ ts ρ ys, Node.production .Catch ts ρ ys ∈ xs → Catch r opts close (.production .Catch ts ρ ys)
  finalizer : ∀ ts ρ ys, Node.production .Finally ts ρ ys ∈ xs → Finally r opts close (.production .Finally ts ρ ys)

theorem assemble (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : Within n (.production .TryStatement us σ xs))
    (children : Children r opts close xs) :
    While.Code r opts close (.production .Statement ts ρ [.production .TryStatement us σ xs]) := by
  apply wrap
  intro path
  obtain ⟨_,found⟩ := pos
  obtain ⟨row,m,h⟩ := projected (Expressions.retained ok.parsed found) (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  all_goals
    cases h
    rename_i kw t
    cases t
    rename_i _ t
    cases t
    rename_i _ rest
  · cases rest
    obtain ⟨body,locals,done,_,left⟩ := children.block _ _ _ (.tail _ (.head _)) (1::path)
    obtain ⟨h,p,caught,middle,_⟩ := children.handler _ _ _ (.tail _ (.tail _ (.head _))) (2::path)
    refine ⟨body,.caught h p,TryAudit.compile_try (locals := locals) ?_,?_,?_⟩
    · exact children_cons (terminal kw) (children_cons done (children_cons caught children_nil))
    · simpa [Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list]
        using pair (us := us) (σ := σ) (kw := _) left middle (.inl rfl)
    · intro closed
      obtain ⟨br,ct⟩ := left.flags closed
      obtain ⟨br',ct'⟩ := middle.flags closed
      simp [Good,Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list,br,ct,br',ct']
  · cases rest
    obtain ⟨body,locals,done,_,left⟩ := children.block _ _ _ (.tail _ (.head _)) (1::path)
    obtain ⟨f,cleanup,right⟩ := children.finalizer _ _ _ (.tail _ (.tail _ (.head _))) (2::path)
    refine ⟨body,.cleanup f,TryAudit.compile_try (locals := locals) ?_,?_,?_⟩
    · exact children_cons (terminal kw) (children_cons done (children_cons cleanup children_nil))
    · simp [Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list]
      exact pair left right (.inr rfl)
    · intro closed
      obtain ⟨br,ct⟩ := left.flags closed
      obtain ⟨br',ct'⟩ := right.flags closed
      simp [Good,Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list,br,ct,br',ct']
  · cases rest with
    | call _ t =>
      cases t
      obtain ⟨body,locals,done,_,left⟩ := children.block _ _ _ (.tail _ (.head _)) (1::path)
      obtain ⟨h,p,caught,middle,_⟩ := children.handler _ _ _ (.tail _ (.tail _ (.head _))) (2::path)
      obtain ⟨f,cleanup,right⟩ := children.finalizer _ _ _ (.tail _ (.tail _ (.tail _ (.head _)))) (3::path)
      refine ⟨body,.both h p f,TryAudit.compile_try (locals := locals) ?_,?_,?_⟩
      · exact children_cons (terminal kw) (children_cons done (children_cons caught
          (children_cons cleanup children_nil)))
      · simp [Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list]
        rw [← List.append_assoc]
        exact triple left middle right
      · intro closed
        obtain ⟨br,ct⟩ := left.flags closed
        obtain ⟨br',ct'⟩ := middle.flags closed
        obtain ⟨br'',ct''⟩ := right.flags closed
        simp [Good,Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list,
          br,ct,br',ct',br'',ct'']

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions
