module

public import Ecma262.Runtime.StatementAudit.Exceptions.Arms
public import Ecma262.Runtime.StatementAudit.Exceptions.Blocks

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Exceptions
open Grammar Declarations ScriptSyntax LoopAudit SourceCode
open Bindings (Retained)
open DeclarationAudit (children_cons children_nil)
open TryAudit (Arms)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {cfg : Config} {src : Source} {n x y : Node} {s : Site}
    {k : NT} {ts us ht ft kw : Stream} {ρ σ η φ : Env} {xs ys hs fs : List Node}
    {path : List Nat} {body caught finish : ScriptBody} {param : Option IR.CatchParam}

/-- The same compiled arms determine the escaping declarations and the
execution relation. The latter includes catch-parameter instantiation,
the selected handler's completion, and the overriding finalizer. -/
def Installed (r : Realm) (opts : Options) (cfg : Config) (x : Node) (path : List Nat) : Prop :=
  ∃ (body : ScriptBody) (arms : Arms) (vars : List Node),
    compile r opts x path cfg false = .ok (.body (arms.program body)) ∧
    namesOnly x vars ∧ namesOf vars = .ok ((arms.program body).variables.flatMap IR.VarDecl.names) ∧
    (arms.program body).freeBreak = false ∧ (arms.program body).freeContinue = false ∧
    ∀ δ, ReferenceRecords.run δ ((arms.program body).run r) = arms.effect δ r body

private def combine (a b : Declarations.Result) : Declarations.Result := do
  return (← a).append (← b)

private def escaping (a : Declarations.Result) : Declarations.Result := do
  return .same (← a).normal.onlyVars

private theorem pair
    (tag : k = .Catch ∨ k = .Finally)
    (left : scopes (.production .Block us σ ys) = .ok a)
    (right : scopes (.production k ht η hs) = .ok b) :
    namesOnly (.production .TryStatement ts ρ
      [.terminal kw,.production .Block us σ ys,.production k ht η hs])
      (a.normal.variables ++ b.normal.variables) := by
  rcases tag with rfl | rfl
  all_goals
    change escaping (combine (scopes _) (scopes _)) = _
    rw [left,right];rfl

private theorem triple
    (first : scopes (.production .Block us σ ys) = .ok a)
    (mid : scopes (.production .Catch ht η hs) = .ok b)
    (last : scopes (.production .Finally ft φ fs) = .ok d) :
    namesOnly (.production .TryStatement ts ρ
      [.terminal kw,.production .Block us σ ys,.production .Catch ht η hs,
       .production .Finally ft φ fs])
      (a.normal.variables ++ b.normal.variables ++ d.normal.variables) := by
  change escaping (combine (combine (scopes _) (scopes _)) (scopes _)) = _
  rw [first,mid,last]; rfl

private theorem closed (p : Facts x body) (q : Facts y caught)
    (kind : arm = Arms.caught caught param ∨ arm = Arms.cleanup caught) :
    (arm.program body).freeBreak = false ∧ (arm.program body).freeContinue = false := by
  rcases kind with rfl|rfl <;>
    simp [Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list,
      p.2.1,p.2.2,q.2.1,q.2.2]

theorem installed (ok : Accepted .script (sourceFeatures r opts) src n)
    (site : Visit r opts n s (.production .TryStatement ts ρ xs) path)
    (p : Retained (base r) .TryStatement (.production .TryStatement ts ρ xs)) :
    Installed r opts (config r (base r) n) (.production .TryStatement ts ρ xs) path := by
  obtain ⟨row,m,h⟩ := projected p (by decide)
  change row ∈ [_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  all_goals
    cases h
    rename_i kw t
    cases t
    rename_i block t
    obtain ⟨body,locals,done,_,facts⟩ := site.child (i := 1) (by decide) rfl block
    obtain ⟨a,left,v⟩ := Facts.scoped facts
    cases t
    rename_i second rest
  · cases rest
    obtain ⟨h,p,caught,hfacts,valid⟩ := handler ok (site.down (i := 2) (by decide) rfl) second
    obtain ⟨b,right,w⟩ := hfacts.scoped
    refine ⟨body,.caught h p,_,TryAudit.compile_try (locals := locals) ?_,
      pair (.inl rfl) left right,?_,?_,?_,fun _ => TryAudit.run_program valid⟩
    · exact children_cons (terminal kw) (children_cons done (children_cons caught children_nil))
    · rw [(TryAudit.var_scope ..).2]
      simpa only [Arms.handler,Arms.finalizer,Option.toList_some,Option.toList_none,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_append] using names_append v w
    · exact (closed facts hfacts (.inl rfl)).1
    · exact (closed facts hfacts (.inl rfl)).2
  · cases rest
    obtain ⟨f,cleanup,ffacts⟩ := finalizer (site.down (i := 2) (by decide) rfl) second
    obtain ⟨b,right,w⟩ := ffacts.scoped
    refine ⟨body,.cleanup f,_,TryAudit.compile_try (locals := locals) ?_,
      pair (.inr rfl) left right,?_,?_,?_,fun _ => TryAudit.run_program True.intro⟩
    · exact children_cons (terminal kw) (children_cons done (children_cons cleanup children_nil))
    · rw [(TryAudit.var_scope ..).2]
      simpa only [Arms.handler,Arms.finalizer,Option.toList_some,Option.toList_none,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_append] using names_append v w
    · exact (closed (param := none) facts ffacts (.inr rfl)).1
    · exact (closed (param := none) facts ffacts (.inr rfl)).2
  · cases rest with
    | call third t =>
      cases t
      obtain ⟨h,p,caught,hfacts,valid⟩ := handler ok (site.down (i := 2) (by decide) rfl) second
      obtain ⟨f,cleanup,ffacts⟩ := finalizer (site.down (i := 3) (by decide) rfl) third
      obtain ⟨b,mid,w⟩ := hfacts.scoped
      obtain ⟨d,last,z⟩ := ffacts.scoped
      refine ⟨body,.both h p f,_,TryAudit.compile_try (locals := locals) ?_,
        triple left mid last,?_,?_,?_,fun _ => TryAudit.run_program valid⟩
      · exact children_cons (terminal kw) (children_cons done (children_cons caught
          (children_cons cleanup children_nil)))
      · rw [(TryAudit.var_scope ..).2]
        simpa only [Arms.handler,Arms.finalizer,Option.toList_some,Option.toList_none,
          List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_append] using
            names_append (names_append v w) z
      all_goals simp [Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list,
        facts.2.1,facts.2.2,hfacts.2.1,hfacts.2.2,ffacts.2.1,ffacts.2.2]

theorem install (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .TryStatement) (ready : Ready r opts n y s k) :
    Installed r opts (config r (base r) n) s.tree s.path := by
  subst k
  obtain ⟨ts,ρ,xs,leaf⟩ := req.production
  have site : Visit r opts n s s.tree s.path :=
    ⟨req.occurrence,req.inheritance,.self,ready⟩
  have original := req.original
  rw [leaf] at site original ⊢
  exact installed ok site (Bindings.retained original)

theorem local_of_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .TryStatement) (ready : Ready r opts n y s k) :
    Local r opts (config r (base r) n) y s := by
  obtain ⟨body,arms,_,compiled,leaf,names,br,ct,_⟩ := install ok req kind ready
  subst k
  exact req.of_vars (by decide) leaf (arms.program body) compiled names
    (TryAudit.var_scope arms body).1 br ct rfl

end Ecma262.Runtime.StatementAudit.Exceptions
